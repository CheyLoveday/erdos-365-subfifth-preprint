"""Exact jet ranks at the balanced critical box, using only Python's stdlib."""
from fractions import Fraction
from itertools import product
from math import comb, gcd
from functools import reduce

MU = Fraction(9, 50)


def rectangle(a, b):
    return list(product(range(a + 1), range(b + 1)))


def primitive(row):
    divisor = reduce(gcd, row, 0)
    if divisor:
        return [value // divisor for value in row]
    return row


def jet_row(columns, p, q):
    return [
        comb(j, q) * comb(2 * i + 3 * (j - q), p) if j >= q else 0
        for i, j in columns
    ]


def add_pivot(pivots, row):
    for k in range(len(row)):
        if not row[k]:
            continue
        if k not in pivots:
            pivots[k] = primitive(row)
            return True
        pivot = pivots[k]
        row = primitive([pivot[k] * v - row[k] * u for v, u in zip(row, pivot)])
    return False


def exact_jets(columns, mu=MU):
    """Minimum-weight row basis of Taylor coefficient matrix over Q."""
    max_p = max(2 * i + 3 * j for i, j in columns)
    max_q = max(j for _, j in columns)
    order = sorted((p * mu + q, p, q) for p in range(max_p + 1) for q in range(max_q + 1))
    pivots = {}
    selected = []
    for weight, p, q in order:
        if add_pivot(pivots, jet_row(columns, p, q)):
            selected.append((p, q, weight))
        if len(selected) == len(columns):
            break
    assert len(selected) == len(columns)
    return selected


def determinant_threshold(a, b, columns, mu=MU):
    h = len(columns)
    chosen = exact_jets(columns, mu)
    w = sum(weight for _, _, weight in chosen)
    return mu + (Fraction(h * (a + b), 5) - w) / comb(h, 2), chosen


def quotient_corners(k, ell, bound):
    """Four conditional corner bases. A corner basis requires a nonzero corner coefficient."""
    best = {}
    for a, b in product(range(1, bound + 1), repeat=2):
        for x, y in product((0, k), (0, ell)):
            columns = [
                (i, j) for i, j in rectangle(a, b)
                if not (x <= i <= a - k + x and y <= j <= b - ell + y)
            ]
            value, _ = determinant_threshold(a, b, columns)
            if (x, y) not in best or value < best[x, y][0]:
                best[x, y] = value, (a, b)
    return best


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--corner-limit", type=int, default=0)
    args = parser.parse_args()
    expected = {
        (3, 1): Fraction(333, 1400), (2, 2): Fraction(193, 900),
        (2, 3): Fraction(21, 100), (3, 2): Fraction(21, 100),
        (3, 3): Fraction(241, 1200), (4, 2): Fraction(548, 2625),
        (2, 4): Fraction(548, 2625), (3, 4): Fraction(1877, 9500),
        (4, 3): Fraction(1877, 9500), (4, 4): Fraction(1451, 7500),
        (4, 5): Fraction(24, 125), (5, 5): Fraction(663, 3500),
    }
    for (a, b), target in expected.items():
        cols = rectangle(a, b)
        theta, jets = determinant_threshold(a, b, cols)
        assert theta == target
        print((a, b), len(cols), sum(p for p, q, w in jets),
              sum(q for p, q, w in jets), theta)
    if args.corner_limit:
        for k, ell in ((2, 2), (2, 3), (3, 2), (3, 3)):
            print((k, ell), quotient_corners(k, ell, args.corner_limit))
