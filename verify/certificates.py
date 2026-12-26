"""Independent checks for the tables and exceptional orbits. Use Python 3.9+."""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, gcd


DUALS = {
    (3, 3, 2): ([-1, 1], -2),
    (3, 3, 3): ([1, -1, 1], 3),
    (3, 4, 4): ([1, -1, 1, 0], 2),
    (3, 5, 5): ([-2, 2, -1, -1, 1], -5),
    (3, 5, 6): ([0, -1, 2, 1, -1, 1], 1),
    (3, 7, 7): ([3, -3, 2, -1, 1, -1, 1, 0], 7),
    (4, 5, 7): ([4, -5, -4, 1, 5, -3, 3, -3, 3], -7),
}
MINORS = {
    (3, 3, 4): 110, (3, 3, 5): 168, (3, 4, 5): 26754,
    (3, 4, 6): 14, (3, 5, 7): 3264, (3, 6, 7): 191862,
    (4, 4, 5): 565488, (4, 4, 6): 5712, (4, 4, 7): 14688,
}


def partitions(a, b, s):
    if not a:
        if s == 0:
            yield ()
        return
    for part in range(min(b, s) + 1):
        for tail in partitions(a - 1, part, s - part):
            yield (part,) + tail


def dual_check(a, b, s):
    vec, target = DUALS[a, b, s]
    shapes = sorted(partitions(a, b, s), key=lambda x: x[::-1])
    assert len(shapes) == len(vec)
    weights = dict(zip(shapes, vec))
    for shape in partitions(a, b, s - 1):
        assert sum(weights.get(shape[:i] + (x + 1,) + shape[i+1:], 0)
                   for i, x in enumerate(shape)) == 0
    value = sum((-1)**j * weights.get((s-j,) + (1,)*j + (0,)*(a-1-j), 0)
                for j in range(min(a, s)))
    assert value == target and 0 < abs(value) < a*b+2 and 2*s <= a*b
    return value


def exponential_pair(k, n, d, rows):
    """Constant and linear terms of a minor of exp(J + u L_d), u^2 = 0."""
    result0, result1 = 0, 0
    for perm in permutations(range(k)):
        inversions = sum(i > j for i, j in combinations(perm, 2))
        part0, part1 = (-1)**inversions, 0
        for row, col in zip(rows, perm):
            plain = Fraction(1, factorial(row-col)) if row >= col else 0
            wrapped = Fraction(1, factorial(row-col+d)) if row >= n-d else 0
            part0, part1 = part0*plain, part1*plain + part0*wrapped
        result0 += part0
        result1 += part1
    return result0, result1


def minors(k, l, s):
    W = k*l
    pairs = []
    for shape in partitions(k, l, W-s):
        rows = tuple(i + r for i, r in enumerate(reversed(shape)))
        c0, c1 = exponential_pair(k, k+l, s+1, rows)
        x, y = c0*factorial(W-s), c1*factorial(W+1)
        assert x == int(x) and y == int(y)
        pairs.append((int(x), int(y)))
    g = gcd(*(x*Y - y*X for (x, y), (X, Y) in combinations(pairs, 2)))
    assert g == MINORS[k, l, s] and g > 0
    residual = g
    while (common := gcd(residual, factorial(W+1))) > 1:
        residual //= common
    assert residual == {(3, 3, 4): 11, (3, 5, 7): 17}.get((k, l, s), 1)
    return g, residual


def small():
    print('Dual evaluations', [dual_check(*key) for key in DUALS])
    # Above 7 either side may be capped at 7 for the test of coverage.
    # The only additions are in k+l-1, already at least 7 if l>=7.
    untreated = {(k, l, s) for k in range(3, 8) for l in range(k, 8)
                 for s in range(2, min(k+l, 8))
                 if not any(a <= k and b <= l and t == s for a, b, t in DUALS)}
    assert untreated == set(MINORS)
    for key in sorted(untreated):
        print('Exponential determinant', key, minors(*key))


def orbit(p, base):
    return {tuple(sorted((a*x+b) % p for x in base))
            for a in range(1, p) for b in range(p)}


def restricted_three(p, seq):
    bits = [1, 0, 0, 0]
    mask = (1 << p) - 1
    for x in seq:
        for j in (3, 2, 1):
            old = bits[j-1]
            bits[j] |= ((old << x) & mask) | (old >> (p-x))
    return bits[3]


def exceptions(p, base, expected):
    n = len(base)
    bound = 3*(n-3)+1
    aps, other = orbit(p, range(n)), orbit(p, base)
    assert aps.isdisjoint(other)
    assert restricted_three(p, base) == (1 << p) - 1 - (1 << 4)
    tested, equality = 0, set()
    for seq in combinations(range(p), n):
        tested += 1
        count = bin(restricted_three(p, seq)).count('1')
        assert count >= bound
        if count == bound:
            equality.add(seq)
    assert tested == comb(p, n)
    assert equality == aps | other
    sizes = (tested, len(equality), len(aps), len(other),
             sum(t[:2] == (0, 1) for t in other))
    assert sizes == expected
    print('All sets, equality, AP, exceptional, exceptional containing 0 and 1', p, sizes)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Please enable assertions.')
    small()
    exceptions(11, (0, 1, 2, 4, 5, 7), (462, 77, 55, 22, 6))
    exceptions(17, (0, 1, 2, 4, 10, 12, 13, 14), (24310, 170, 136, 34, 7))
