"""Rebuild all local modules and replay the aggregate in a fresh Lean kernel."""
from __future__ import annotations

import os
from pathlib import Path
import re
import resource
import subprocess
from tempfile import TemporaryDirectory
import time


def module_order(sources: dict[str, Path], target: str) -> list[str]:
    """Collect local imports before their users; Lean resolves library imports."""
    visited: set[str] = set()
    order: list[str] = []

    def visit(name: str) -> None:
        if name in visited:
            return
        visited.add(name)
        for imported in re.findall(r"^import\s+([\w.]+)", sources[name].read_text(), re.M):
            if imported in sources:
                visit(imported)
        order.append(name)

    visit(target)
    unused = sources.keys() - visited
    if unused:
        raise ValueError(f"Modules outside the import root: {sorted(unused)}")
    return order


def main() -> None:
    source = Path(__file__).resolve().parent
    target = "CompanionProofs"
    sources = {path.stem: path for path in source.glob("*.lean")}
    order = module_order(sources, target)
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    requested = 256 * 1024**2
    if soft != resource.RLIM_INFINITY and soft < requested:
        resource.setrlimit(resource.RLIMIT_STACK,
                           (requested if hard == resource.RLIM_INFINITY else min(requested, hard), hard))
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    with TemporaryDirectory(prefix="replay-", dir=source.parent / ".lake") as temp:
        build = Path(temp)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(build), env["LEAN_PATH"]])
        env["LEAN_NUM_THREADS"] = "1"
        for name in order:
            start = time.monotonic()
            subprocess.run(["lean", "-j1", "-s", "131072", "-DwarningAsError=true",
                            "-R", source, "-o", build / f"{name}.olean", sources[name]],
                           env=env, check=True)
            print(f"Compiled {name} ({time.monotonic()-start:.2f} s)", flush=True)
        print(f"Compiled all {len(order)} local modules.", flush=True)
        start = time.monotonic()
        subprocess.run(["leanchecker", "--fresh", "--verbose", target], env=env, check=True)
        print(f"Fresh kernel replay passed ({time.monotonic()-start:.2f} s).", flush=True)


if __name__ == "__main__":
    main()
