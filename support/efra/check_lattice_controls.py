"""Exact finite controls for the cusp, original grid and bordered minor."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt


def sign_in_quadratic_field(a, b, t):
    """Sign of a - b*sqrt(t), with rational inputs and t positive."""
    if b < 0:
        return -sign_in_quadratic_field(-a, -b, t)
    if not b:
        return (a > 0) - (a < 0)
    if a < 0:
        return -1
    difference = a*a - b*b*t
    return (difference > 0) - (difference < 0)


def floor_sqrt(rational):
    return isqrt(rational.numerator // rational.denominator)


def minimum_squared(R, delta, seed_squared):
    s2 = R*delta
    best_a, best_b = 1/s2, 0  # horizontal unit vector
    # A minimizing vector is no longer than 1/s, so |q| <= 1/s².
    for q in range(1, int(1/s2) + 1):
        centre_squared = (R*q)**2 * seed_squared
        floor = floor_sqrt(centre_squared)
        for p in (floor, floor+1):
            a = (p*p + centre_squared)/s2 + q*q*s2
            b = 2*p*R*q/s2
            if sign_in_quadratic_field(a-best_a, b-best_b, seed_squared) < 0:
                best_a, best_b = a, b
    return best_a, best_b


def window_cover(R, delta, seed_squared, v):
    """Enumerate the numerator and denominator windows used in the tail proof."""
    s2 = R*delta
    for q in range(1, floor_sqrt(v*v/s2)+1):
        D = R*q
        for p in range(int(3*D)+1):
            if sign_in_quadratic_field(p*p + D*D*seed_squared-v*v*s2,
                                       2*p*D, seed_squared) < 0:
                return True
    return False


def check_grid():
    boxes = [(4, F(1), F(1, 4)), (8, F(4), F(1, 4)),
             (16, F(1), F(1, 16)), (24, F(9, 4), F(1, 12)),
             (32, F(4), F(1, 32))]
    thresholds = [F(1, 8), F(1, 4), F(1, 2), F(3, 4), F(1)]
    checked = short = boundaries = 0
    for M, R, delta in boxes:
        assert R >= 1 and 0 < R*delta <= 1 and M*delta >= 1
        for reverse in (False, True):
            counts = [0] * len(thresholds)
            covers = [0] * len(thresholds)
            for j in range(3*M+1):
                t = F(M+j, 2*M)
                if reverse:
                    t = 1/t
                a, b = minimum_squared(R, delta, t)
                for k, v in enumerate(thresholds):
                    cmp = sign_in_quadratic_field(a-v*v, b, t)
                    cover = window_cover(R, delta, t, v)
                    assert cmp >= 0 or cover, (M, R, delta, j, reverse, v)
                    counts[k] += cmp < 0
                    covers[k] += cover
                    checked += 1
                    short += cmp < 0
                    boundaries += cmp == 0
            for v, count, covered in zip(thresholds, counts, covers):
                assert count <= covered <= 1044*M*v*v
    assert short and boundaries
    # Exact threshold equality at seed one, in both orientations.
    a, b = minimum_squared(F(1), F(1, 16), F(1))
    assert a-b == F(1, 16)
    # With the mesh hypothesis removed the stated strict bound can fail.
    delta, v = F(1, 2**20), F(1, 512)
    assert delta < v*v and 1044*v*v < 1  # M=R=y=1; vector (1,1)
    return checked, short, boundaries


def check_cusp_and_minor():
    # 288 = 2³·6², 289 = 1³·17². Both orientations use the same pair.
    s, t = F(2), F(17, 6)
    assert 36*(t*t-s**3)-1 == 0
    s, t = 1/s, 1/t
    assert 36*s**3-36*t*t-s**3*t*t == 0
    for w in (F(-2), F(0), F(1, 3), F(2)):
        s, t = w*w, w**3
        assert 36*(t*t-s**3)-1 == -1
        assert 36*s**3-36*t*t-s**3*t*t == -w**12
    # The sharp general-form example is (w-1)^d at R=y=1.
    for d in (0, 1, 6, 12, 19):
        delta = F(1, 16)
        coeff = [comb(d, i)*(-1)**(d-i) for i in range(d+1)]
        shifted = [delta**i * sum(c*comb(j, i) for j, c in enumerate(coeff) if j >= i)
                   for i in range(d+1)]
        assert shifted == [0]*d + [delta**d]
    # E=(1,1,1), C=(2,1,0), S=(1,-1,0), L=(1,0,0).
    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    C, S, L = (2, 1, 0), (1, -1, 0), (1, 0, 0)
    for E, same_zero in [((1, 1, 1), True), ((1, 2, 1), False)]:
        product = dot(E, C)*dot(L, S)
        bordered = product - dot(E, S)*dot(L, C)
        assert (dot(E, S) == 0) == (product == bordered) == same_zero


def check_shifted_source():
    # Exact arithmetic in Q(sqrt(2)) for the two charts of 288,289.
    def add(x, y):
        return (x[0]+y[0], x[1]+y[1])

    def mul(x, y):
        return (x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0])

    def scale(x, a):
        return (a*x[0], a*x[1])

    z, step, h = F(5, 4), F(1, 8), F(1, 32)
    for reverse in (False, True):
        s, t = (F(1, 2), F(6, 17)) if reverse else (F(2), F(17, 6))
        w = (F(0), F(1, 2) if reverse else F(1))
        cube = mul(w, mul(w, w))
        xi = scale(add(w, (-z, 0)), 1/step)
        zeta = scale(add((t, 0), scale(cube, -1)), 1/h)

        def shifted_value(seed):
            wx = add((seed, 0), scale(xi, step))
            sx = mul(wx, wx)
            tx = add(mul(sx, wx), scale(zeta, h))
            t2, s3 = mul(tx, tx), mul(mul(sx, sx), sx)
            if reverse:
                base = add(scale(add(s3, scale(t2, -1)), 36), scale(mul(s3, t2), -1))
            else:
                base = add(scale(add(t2, scale(s3, -1)), 36), (-1, 0))
            return sx, tx, mul(mul(xi, zeta), base)

        assert shifted_value(z) == ((s, 0), (t, 0), (0, 0))
        assert shifted_value(z+step)[2] != (0, 0)


def check_moment_endpoint():
    # A quadratic tail can hold with constant one while its second negative
    # moment divided by M grows without bound with the number of scales.
    for depth in range(1, 10):
        M = 4**depth
        bands = [(F(1, 2**k), 3*(M//4**(k+1))) for k in range(depth)]
        bands.append((F(1, 2**depth), 1))
        for v, _ in bands:
            assert sum(count for length, count in bands if length <= v) == M*v*v
        assert sum(count/length for length, count in bands) < F(3, 2)*M
        assert sum(count/length**2 for length, count in bands) == M*(1+F(3*depth, 4))


def check_scaled_coefficients():
    # Coefficients of F(w²,w³+h*zeta), w=R*y+R*delta*xi, at R=4.
    # X=16 and m=1/2 make every weight factor rational and R*delta=1.
    R, y, delta, normal = F(4), F(5, 4), F(1, 4), F(1, 16)

    def expand(terms, tangent, normal_scale):
        coefficients = {}
        for (l, k), value in terms.items():
            for j in range(k+1):
                degree = 2*l+3*(k-j)
                factor = F(value, 2**12)*comb(k, j)*(R**3*normal_scale)**j
                for i in range(degree+1):
                    term = factor*comb(degree, i)*(R*y)**(degree-i)*(R*tangent)**i
                    coefficients[i, j] = coefficients.get((i, j), 0)+term
        return {e: value for e, value in coefficients.items() if value}

    for factor in [{(0, 2): 36, (3, 0): -36, (0, 0): -1},
                   {(3, 0): 36, (0, 2): -36, (3, 2): -1}]:
        before, after = expand(factor, 1, 1), expand(factor, delta, normal)
        assert before.keys() == after.keys()
        for k, l in [(0, 0), (2, 1), (0, 3)]:
            for (i, j), value in before.items():
                shifted = delta**k*normal**l*after[i, j]
                assert shifted == delta**(i+k)*normal**(j+l)*value
        assert any(after[i, j] != delta**i*normal**j*after[i, j] for i, j in after)


def check_selected_minor():
    # At X=4 and m=1/2, dilating 2U+3z gives xi+(3/4)zeta.
    polynomial = {(1, 0): 2, (0, 1): 3}
    shifts = [(0, 0), (1, 0), (0, 1)]
    rows = [(i+1, j) for i, j in shifts]
    selected = [[F(1, 2)**i*F(1, 4)**j*polynomial.get((i-u, j-v), 0)
                 for u, v in shifts] for i, j in rows]
    assert selected == [[1, 0, 0], [0, F(1, 2), 0], [0, F(3, 8), F(1, 4)]]
    assert selected[0][0]*selected[1][1]*selected[2][2] == F(1, 8)

    for r, q in product(range(2, 6), range(2, 4)):
        for i, j in product(range(r+1), range(q+1)):
            for z in (F(2), F(3, 5)):
                assert z**(4*i+6*j-2*r-3*q) == (1/z)**(4*(r-i)+6*(q-j)-2*r-3*q)


def check_original_smooth_rows():
    # Two actual starts share the same smooth point of -193s+66t+188 modulo 2.
    rows = [(8, 2, 1, 1, 3), (235224, 6, 1, 33, 485)]
    p, R = 2, F(1, 4)
    exponents = list(product(range(2), repeat=2))
    cleared, direct, reciprocal, factors = [], [], [], []
    for n, b, d, u, v in rows:
        assert n == b**3*u**2 and n+1 == d**3*v**2
        s, t = F(b, d), F(v, u)
        assert -193*s+66*t+188 == 0 and -193 % p
        # The (1,1) rectangle has quotient dimension three and only two rows.
        # The s coefficient is the unique odd pivot of F. The second
        # relation has zero s coefficient and cannot be a multiple of F.
        assert 193*s*t-1356*t+2910 == 0
        assert d*u % p and (b*pow(d, -1, p) % p, v*pow(u, -1, p) % p) == (0, 1)
        assert b*v % p == 0  # using the reciprocal modular tuple loses this prime
        S, T = s/R**2, t/R**3
        factors.append(S*T)
        cleared.append([b**i*d**(1-i)*v**j*u**(1-j) for i, j in exponents])
        direct.append([S**i*T**j for i, j in exponents])
        reciprocal.append([((1/s)/(1/R)**2)**(1-i)*((1/t)/(1/R)**3)**(1-j)
                           for i, j in exponents])
        assert S != s/(R**2)**2  # distinguish R from the donor's centered parameter
    nonzero = 0
    for i, j in combinations(range(len(exponents)), 2):
        def minor(matrix):
            return matrix[0][i]*matrix[1][j]-matrix[0][j]*matrix[1][i]

        assert minor(cleared) % p == 0
        assert minor(direct) == factors[0]*factors[1]*minor(reciprocal)
        nonzero += minor(cleared) != 0
    assert nonzero == 6
    assert cleared[0][0]*cleared[1][1]-cleared[0][1]*cleared[1][0] == 386

    # p=61 also distinguishes the two denominators at a single smooth source.
    n, b, d, u, v = 465124, 1, 5, 682, 61
    assert n == b**3*u*u and n+1 == d**3*v*v and 5*F(b, d) == 1
    assert d*u % 61 and 5 % 61 and b*v % 61 == 0


def check_real_weight_difference():
    # X-independent controls for the prefix count and the subtraction.
    # Include tied weights and augmented modes disjoint from the shifts.
    for m in (F(79, 500), F(1, 6), F(3, 16), F(1, 2)):
        weight = {e: m*e[0]+e[1] for e in product(range(21), range(5))}
        ranked = sorted(weight, key=lambda e: (weight[e], e))
        for shifts_count in (1, 5, 12, 20):
            shifts = ranked[:shifts_count]
            cutoff = weight[shifts[-1]]
            prefix_count = sum(w <= cutoff for w in weight.values())
            assert 2*m*prefix_count <= (cutoff+m+F(1, 2))**2
            for used in (ranked[:shifts_count+4], ranked[shifts_count:2*shifts_count+4]):
                assert len(used) == shifts_count+4
                difference = sum(weight[e] for e in used)-sum(weight[e] for e in shifts)
                assert difference >= 4*cutoff
                assert (difference/4+1+m)**2 >= 2*m*shifts_count


if __name__ == "__main__":
    check_cusp_and_minor()
    check_shifted_source()
    check_moment_endpoint()
    check_scaled_coefficients()
    check_selected_minor()
    check_original_smooth_rows()
    check_real_weight_difference()
    checked, short, boundaries = check_grid()
    print(f"Passed {checked} exact index/threshold comparisons, including "
          f"{short} short vectors and {boundaries} equalities.")
    print("Passed the occupied cusp, degree drop, reciprocal, mesh, wrong-row, "
          "shifted-source, coefficient scaling, selected minor, centered height, original smooth minors "
          "and moment endpoint controls. Passed 32 real-weight subtraction controls.")
