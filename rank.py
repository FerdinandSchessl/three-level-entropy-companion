"""Integer certificates for the rank-three height and ordered count region."""
from collections import defaultdict
from itertools import product
from math import comb, prod

PRIMES = (2, 3, 5)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def floor_log(number, base):
    exponent = 0
    while number >= base:
        number //= base
        exponent += 1
    return exponent


def modular_small_count(bound):
    """Check raw powers on a differently indexed copy of the small ordered region."""
    modulus = 1_000_000_007
    values = [pow(n, n, modulus) for n in range(bound+1)]
    inverses = [pow(value, -1, modulus) for value in values]
    powers = [n**n for n in range(bound+1)]
    hits = []
    covered = 0
    # c=i, v=j+t and a=h+3t are equivalent to 1 <= i < j < h <= bound-4t.
    for t in range(1, (bound-3)//4 + 1):
        last = bound - 4*t
        eligible = defaultdict(list)
        inverse_c_ratio = [values[i] * inverses[i+t] % modulus for i in range(last+1)]
        for j in range(last-1, 1, -1):
            largest_left = j + 1 + 3*t
            ratio = values[largest_left+t] * inverses[largest_left] % modulus
            eligible[ratio].append(largest_left)
            v = j+t
            b = v+2*t
            middle = values[b] * inverses[v] % modulus
            for c in range(1, j):
                needed = middle * inverse_c_ratio[c] % modulus
                for a in eligible.get(needed, ()):
                    hits.append((a,b,c,t))
                    require(powers[a] * powers[b] * powers[c] != powers[a+t] * powers[v] * powers[c+t],
                            "direct product equality after modular filter")
            covered += (j-1) * (last-j)
    require(covered == 5724473040, "modular coverage of the small ordered region")
    expected = [(843,834,535,12), (744,724,64,13), (802,748,681,15),
                (553,487,190,23), (768,634,178,67), (449,376,68,79)]
    require(sorted(hits) == sorted(expected), "independent list of modular coincidences")
    def weighted_twos(n):
        exponent = (n & -n).bit_length() - 1
        return n * exponent

    imbalances = []
    for a, b, c, t in sorted(hits):
        left = sum(map(weighted_twos, (a, b, c)))
        right = sum(map(weighted_twos, (a+t, b-2*t, c+t)))
        imbalances.append(left - right)
    require(imbalances == [-1066, -3266, 3366, 5956, -508, 24], "dyadic witnesses")
    return {"modulus": modulus, "ordered_congruence_hits_a_b_c_t": sorted(hits),
            "weighted_2_adic_imbalances": imbalances, "product_equalities": 0}


def rank_three_certificate():
    # Expand first at the all-one row and then at the energy row (0,1,2,1,2).
    # For each of the three normalized valuation rows this gives three entries.
    projected = [
        (c - 2*b + a, d - b, e - 2*b + a)
        for a, b, c, d, e in product((0, 1), repeat=5)
    ]
    extremum = max(
        abs(a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g))
        for (a,b,c), (d,e,f), (g,h,i) in product(projected, repeat=3)
    )
    require(extremum == 4, "rank-three determinant on the endpoint cube")
    caps = [8191]
    while True:
        old = caps[-1]
        new = 4 * prod(floor_log(old, prime) for prime in PRIMES)
        if new >= old:
            break
        caps.append(new)
    require(caps == [8191, 1920, 960, 864], "rank-three height descent")

    # A deterministic linear projection of the *full* prime valuation vector.
    # The exact integer products decide every equality under this projection.
    bound = caps[-1]
    factors = [0] * (bound + 1)
    for prime in range(2, bound + 1):
        if factors[prime] == 0:
            power = prime
            while power <= bound:
                for multiple in range(power, bound + 1, power):
                    factors[multiple] += prime
                power *= prime
    scores = [n * weight for n, weight in enumerate(factors)]
    powers = [n**n for n in range(bound + 1)]
    inspected_av = 0
    ordered = 0
    projected_ties = 0
    for t in range(1, (bound - 1) // 4 + 1):
        outer = [scores[n+t] - scores[n] for n in range(bound - t + 1)]
        eligible_c = defaultdict(list)
        for v in range(t+2, bound - 3*t):
            eligible_c[outer[v-t-1]].append(v-t-1)
            target = scores[v+2*t] - scores[v]
            largest_count_choices = bound - t - (v + 2*t)
            inspected_av += largest_count_choices
            ordered += largest_count_choices * (v - t - 1)
            for a in range(v + 2*t + 1, bound - t + 1):
                hits = eligible_c.get(target - outer[a], ())
                for c in hits:
                    projected_ties += 1
                    require(powers[a] * powers[v+2*t] * powers[c] !=
                            powers[a+t] * powers[v] * powers[c+t],
                            f"unrestricted integer entropy collision at {(a,v+2*t,c,t)}")
    maximum_labels = [bound - 4*t for t in range(1, (bound-1)//4 + 1)]
    expected_ordered = sum(comb(s, 3) for s in maximum_labels)
    expected_av = sum(comb(s-1, 2) for s in maximum_labels)
    require((ordered, inspected_av) == (expected_ordered, expected_av), "rank-three coverage")
    require((ordered, inspected_av, projected_ties) == (5724473040, 26548415, 49420),
            "rank-three enumeration totals")
    return {
        "five_column_cube_extremum": extremum,
        "successive_caps": caps,
        "count_of_a_v_t_combinations": inspected_av,
        "ordered_positive_sextuples": ordered,
        "projected_ties_checked_by_integer_products": projected_ties,
        "unrestricted_prime_entropy_collisions_at_A_le_864": 0,
        "independent_modular_check": modular_small_count(bound),
    }
