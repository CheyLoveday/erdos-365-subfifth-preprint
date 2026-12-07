"""Verify the ambient determinant budgets on the entire E365 residual profile."""

from fractions import Fraction
from math import comb, isqrt


Q = Fraction
SCALE = 100_000
RESIDUAL = range(25_500, 46_300)
SUBTOTAL = Q(1993, 10_000)
COMPLEMENT = Q(792193, 3973536)
SHAPES = ((2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3), (5, 2), (5, 3))


def angular_exponent(psi):
    return Q(9, 8) * psi * (1 - Q(3, 2) * psi)


def sqrt_lower(value):
    numerator = value.numerator * SCALE**2
    return Q(isqrt(numerator // value.denominator), SCALE)


def main():
    # Every shape is tested on the whole interval, including both endpoints.
    cells = []
    for tick in RESIDUAL:
        left, right = Q(tick, SCALE), Q(tick + 1, SCALE)
        m_left, m_right = angular_exponent(left), angular_exponent(right)
        m_low = min(m_left, m_right)
        m_high = Q(3, 16) if left <= Q(1, 3) <= right else max(m_left, m_right)
        cells.append((left, right, m_low, m_high))

    assert cells[0][0] == Q(51, 200) and cells[-1][1] == Q(463, 1000)
    assert SUBTOTAL < COMPLEMENT < Q(1, 5)
    mesh_min, mesh_max = min(cell[2] for cell in cells), max(cell[3] for cell in cells)
    assert Q(79, 500) <= mesh_min <= mesh_max == Q(3, 16)
    # A least shift has weight at most 4095*m + 511 throughout the profile.
    assert (7330-4095)*mesh_min > 511 and 4095*mesh_max+511 < 1279
    for r, q in SHAPES:
        a, c = (2048, 1024) if (r, q) == (2, 2) else (1536, 1024)
        degree = 2 * r + 3 * q
        shifts = (a - r + 1) * (c - q + 1)
        assert shifts <= 4096*512
        assert max(2*a+3*c, 7329+degree) < 7349
        assert max(c, 1278+q) < 1282
        assert ((r+a)*c)*r <= 7_889_920
        rank = (a + 1) * (c + 1) - shifts
        pairs = comb(rank, 2)
        moment = Q(degree * shifts, pairs)
        assert 0 < moment < 2

        upper = Q(0)
        for left, right, m_low, m_high in cells:
            c_high = max(
                rank * (c + (a - Q(3, 2) * c) * psi) / 2
                for psi in (left, right)
            )
            weights_low = rank * (sqrt_lower(2 * m_low * shifts) - 1 - m_high)
            numerator = c_high - weights_low + degree * m_high * shifts / 2
            budget = m_high + max(0, numerator / pairs)
            upper = max(upper, budget)
        assert upper < SUBTOTAL, (r, q, upper)
        ceiling = -(-upper.numerator * 10**8 // upper.denominator)
        print(f"({r},{q})  ({a},{c})  {rank:5}  moment={moment}  upper<=0.{ceiling:08d}")

    print(f"Global zero-slack exponent: {COMPLEMENT}")


if __name__ == "__main__":
    main()
