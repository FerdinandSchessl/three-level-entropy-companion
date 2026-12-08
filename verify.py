#!/usr/bin/env python3
"""Run the finite parts of the proof with Python 3.12 and its standard library."""
import argparse
from fractions import Fraction
from itertools import product
import json
from math import isqrt, prod

from forest import certificate as forest_certificate
from rank import rank_three_certificate


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def examples():
    # Test the entropy and energy conditions independently of the rank calculations.
    cases = (
        ((2, 3, 1), (3, 1, 2), (0, 1, 2), True, Fraction(5, 6)),
        ((12, 3, 3), (9, 8, 1), (0, 2, 5), True, Fraction(7, 6)),
        ((18, 14, 7, 3), (21, 9, 8, 4), (0, 1, 2, 3), True, Fraction(37, 42)),
        ((8, 6, 1), (9, 4, 2), (0, 1, 2), False, Fraction(8, 15)),
    )
    for left, right, energies, equal, mean in cases:
        require(sum(left) == sum(right), "common total")
        for counts in (left, right):
            require(Fraction(sum(e*n for e, n in zip(energies, counts)), sum(counts)) == mean,
                    "mean energy")
        first, second = (prod(n**n for n in values) for values in (left, right))
        require((first == second) == equal, "entropy product")
    left, right = (7000, 4000, 1000), (7783, 2434, 1783)
    for counts in (left, right):
        require(sum(counts) == 12000 and counts[1] + 2*counts[2] == 6000, "fixed energy")
    require(sum(abs(a-b) for a,b in zip(left, right)) == 3132, "total variation")
    first, second = (prod(n**n for n in values) for values in (left, right))
    require(second < first and 50*first < 53*second and 125*second < 119*first,
            "entropy gap at fixed denominator")
    return len(cases)


def primes():
    def prime(p):
        return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))

    odd = [p for p in range(3, 298, 2) if prime(p)]
    hits = [p for p in odd if pow(2, p - 1, p*p) == 1]
    require(len(odd) == 61 and not hits, "odd primes up to 297")
    require(prime(1093) and pow(2, 1092, 1093**2) == 1, "positive modular control")
    for e, cap in ((2, 91), (3, 148)):
        exponent = 6*e
        require(2**cap <= 2*(4*cap**2)**(3*e), "last admissible exponent")
        b = cap + 1
        require(2**b > 2*(4*b**2)**(3*e) and (b + 1)**exponent < 2*b**exponent,
                "first excluded exponent and tail")
    require(2**42 > 512*42**6 and 2*42**6 > 43**6, "local height")
    # Check the polynomial identity at a determining grid: degree at most two
    # in each variable and three distinct values per variable.
    for i, j, k in product((-1, 1), repeat=3):
        for X, Y, Z, t in product(range(3), repeat=4):
            x, y, z = X-i*t, Y-2*j*t, Z-k*t
            require(4*x*z - i*k*y*y == 4*X*Z - i*k*Y*Y - 4*i*k*t*(i*X - j*Y + k*Z),
                    "sign identity")
    return {"tested_odd_primes": len(odd), "residue_one": hits, "positive_control": 1093,
            "energy_entropy_examples": examples()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part", choices=("primes", "rank", "forest"))
    part = parser.parse_args().part
    check = {"primes": primes, "rank": rank_three_certificate, "forest": forest_certificate}[part]
    print(json.dumps(check(), indent=2))
    print("PASS", part)


if __name__ == "__main__":
    main()
