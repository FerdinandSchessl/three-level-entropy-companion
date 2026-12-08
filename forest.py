"""Enumerate the possible lower endpoint values in units of the common step."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import gcd


@dataclass(frozen=True)
class Endpoint:
    name: str
    axis: str
    offset: int
    upper: bool
    side: str


# Starting at c, the fixed offsets increase by 1, 0, 2, 0, 1.
# At each of the two zero increments there is a strictly positive free gap.
ENDS = (
    Endpoint("c", "z", 0, False, "left"),
    Endpoint("w", "z", 1, True,  "right"),
    Endpoint("v", "y", 1, False, "right"),
    Endpoint("b", "y", 3, True,  "left"),
    Endpoint("a", "x", 3, False, "left"),
    Endpoint("A", "x", 4, True,  "right"),
)
WIDTH = {"x": 1, "y": 2, "z": 1}
LIMIT = 2**149 - 1


def profiles(limit):
    bits = limit.bit_length() - 1
    for h in range(3, bits + 1):
        for factor in range(3, h + 1, 2):
            s, power = 1, factor
            while h % power == 0:
                exact_part = gcd(h // power, factor) == 1
                if exact_part and gcd(h, s) == 1 and factor**(h + s) <= limit:
                    yield h, s, factor
                s += 1
                power *= factor


def transfers(source, target, large, small, profile, dyadic):
    """Return pairs of lower endpoints on the source axis and the target axis."""
    h, s, factor = profile
    ratio = Fraction(h + s, h)
    from_large = source == large
    weight = factor**(h if from_large else h + s)
    target_factor = 1 / ratio if from_large else ratio
    min_gap = large.offset - small.offset
    for numerator, denominator in dyadic:
        # The opposite endpoint divided by the source equals 2**d / weight.
        difference = numerator - weight * denominator
        if difference == 0 or (difference < 0) != source.upper:
            continue
        top = WIDTH[source.axis] * weight * denominator
        bottom = abs(difference)
        # Compare (U-V)/t to its fixed offset before constructing the fractions.
        if top * s <= min_gap * bottom * (h + s if from_large else h):
            continue
        hit = Fraction(top, bottom)
        own_lower = hit - WIDTH[source.axis] * source.upper
        other_lower = target_factor * hit - WIDTH[target.axis] * target.upper
        if other_lower > 0:
            yield own_lower, other_lower


def certificate():
    bits = LIMIT.bit_length() - 1
    dyadic = [(1 << max(d, 0), 1 << max(-d, 0)) for d in range(-bits, bits + 1)]
    candidates = list(profiles(LIMIT))
    if len(candidates) != 63:
        raise ArithmeticError("profile count")
    lists = {(a, b): set() for a in WIDTH for b in WIDTH if a != b}
    singles = []
    for small, large in combinations(ENDS, 2):
        if large.axis == small.axis or large.side == small.side:
            continue
        for profile in candidates:
            left = list(transfers(large, small, large, small, profile, dyadic))
            right = list(transfers(small, large, large, small, profile, dyadic))
            for source, target, values in ((large, small, left), (small, large, right)):
                lists[source.axis, target.axis].update(int(other) for _, other in values)
            for direct, _ in left:
                for _, other in right:
                    if int(direct) == int(other):
                        raise ArithmeticError("consistent single-group placement")
                    h, s, _ = profile
                    singles.append([large.name + small.name, str(Fraction(h + s, h)),
                                    int(direct), int(other)])
    for target in WIDTH:
        first, second = [lists[source, target] for source in WIDTH if source != target]
        if first & second:
            raise ArithmeticError("overlapping lower-endpoint ranges")
    rows = {f"{a} to {b}": sorted(values) for (a, b), values in sorted(lists.items())}
    return {"profiles": len(candidates), "floors": rows, "single": sorted(singles)}
