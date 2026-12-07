"""Certify uniform full-rectangle bounds with unrestricted jets or exact jet ranks."""
from fractions import Fraction
from math import comb


def weight_branches(h):
    limit = Fraction(3, 16)
    crossing = {Fraction(0), limit}
    for denominator in range(1, h):
        for numerator in range(1, 1 + int(limit * denominator)):
            crossing.add(Fraction(numerator, denominator))
    endpoints = sorted(crossing)
    branches = set()
    for left, right in zip(endpoints, endpoints[1:]):
        mu = (left + right) / 2
        jets = sorted(
            (p * mu + q, p, q)
            for p in range(h)
            for q in range(1 + int((h - 1) * mu))
        )[:h]
        branches.add((sum(p for _, p, q in jets), sum(q for _, p, q in jets)))
    return branches


def exact_weight_branches(a, b):
    from frontier_exact import exact_jets, rectangle

    limit = Fraction(3, 16)
    max_p = 2 * a + 3 * b
    crossing = {Fraction(0), limit}
    for delta_q in range(1, b + 1):
        for delta_p in range(1, max_p + 1):
            m = Fraction(delta_q, delta_p)
            if m < limit:
                crossing.add(m)
    endpoints = sorted(crossing)
    columns = rectangle(a, b)
    branches = set()
    for left, right in zip(endpoints, endpoints[1:]):
        jets = exact_jets(columns, (left + right) / 2)
        branches.add((sum(p for p, _, _ in jets), sum(q for _, q, _ in jets)))
    return branches


def maximum_profile(a, b, *, exact=False):
    h = (a + 1) * (b + 1)
    n = comb(h, 2)
    best = None
    branches = exact_weight_branches(a, b) if exact else weight_branches(h)
    for p_sum, q_sum in branches:
        constant = Fraction(h * b, 2) - q_sum
        linear = Fraction(9, 8) * (n - p_sum) + Fraction(h * (2 * a - 3 * b), 4)
        quadratic = Fraction(27, 16) * (n - p_sum)
        nodes = [Fraction(0), Fraction(2, 3)]
        if quadratic:
            vertex = linear / (2 * quadratic)
            if nodes[0] < vertex < nodes[1]:
                nodes.append(vertex)
        for psi in nodes:
            theta = (constant + linear * psi - quadratic * psi**2) / n
            candidate = theta, psi, p_sum, q_sum
            if best is None or theta > best[0]:
                best = candidate
    return best


def unrestricted_at(a, b, psi):
    h = (a + 1) * (b + 1)
    n = comb(h, 2)
    mu = Fraction(9, 8) * psi * (1 - Fraction(3, 2) * psi)
    weights = sorted(mu * p + q for p in range(h) for q in range(h))
    clear = h * (a * psi / 2 + b * (Fraction(1, 2) - 3 * psi / 4))
    return mu + (clear - sum(weights[:h])) / n


if __name__ == "__main__":
    expected = {
        (5, 4): (Fraction(45769, 229680), Fraction(157, 495), 160, 20),
        (6, 3): (Fraction(119743, 598752), Fraction(107, 297), 147, 17),
        (6, 4): (Fraction(1871, 9520), Fraction(1, 3), 206, 26),
        (6, 6): (Fraction(2311609, 11712960), Fraction(1147, 3735), 346, 47),
    }
    for rectangle, target in expected.items():
        result = maximum_profile(*rectangle)
        assert result == target
        print(rectangle, result)
    exact_expected = {
        (5, 4): (Fraction(8576, 43065), Fraction(94, 297), 171, 18),
        (6, 3): (Fraction(792193, 3973536), Fraction(713, 1971), 159, 15),
        (5, 3): (Fraction(25873, 129168), Fraction(121, 351), 120, 12),
        (6, 4): (Fraction(11, 56), Fraction(1, 3), 217, 24),
    }
    for rectangle, target in exact_expected.items():
        result = maximum_profile(*rectangle, exact=True)
        assert result == target
        print("exact-rank", rectangle, result)
    restricted = {
        (5, 1, Fraction(51, 200)): Fraction(2802757, 14080000),
        (1, 4, Fraction(463, 1000)): Fraction(8971037, 45000000),
        (3, 4, Fraction(197, 500)): Fraction(7969009, 40000000),
        (4, 3, Fraction(197, 500)): Fraction(150811171, 760000000),
    }
    for arguments, target in restricted.items():
        assert unrestricted_at(*arguments) == target < Fraction(792193, 3973536)
        print("restricted endpoint", arguments, target)
