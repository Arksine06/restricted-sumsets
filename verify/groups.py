"""Independent exhaustive checks in cyclic and noncyclic groups of equal order.

For the two groups of order 121 we test every six-set up to the elementary
normalizations described below. No theorem about equality sets is used to
discard a candidate. Standard library, Python 3.10+.
"""
from itertools import combinations
from math import comb


def addition(p, vector):
    n = p*p
    if vector:  # x+p*y encodes (x,y) in the two-dimensional vector space
        return [[(a % p + b % p) % p + p*((a//p + b//p) % p)
                 for b in range(n)] for a in range(n)]
    return [[(a+b) % n for b in range(n)] for a in range(n)]


def triples(X, add):
    return {add[add[x][y]][z] for x, y, z in combinations(X, 3)}


def six_models(add):
    """Generate representations, then forget the step and start by deduplication."""
    p, n = 11, len(add)
    pattern = sorted({0} | {a*a % p for a in range(1, p)})
    AP, extra = set(), set()
    for d in range(1, n):
        walk = [0]
        for _ in range(p):
            walk.append(add[walk[-1]][d])
        for shift in add:
            AP.add(tuple(sorted(shift[i] for i in walk[:6])))
            if walk[p] == 0:
                extra.add(tuple(sorted(shift[walk[i]] for i in pattern)))
    assert AP.isdisjoint(extra)
    for X in AP | extra:
        assert len(set(X)) == 6 and len(triples(X, add)) == 10
    return AP, extra


def normalized_six(add):
    """Test all subsets containing the ordered pair 0,1. Bit i represents sum i."""
    n = len(add)
    bits = [[1 << t for t in line] for line in add]
    winners = set()
    tested = 0
    for a, b, c in combinations(range(2, n-1), 3):
        X = (0, 1, a, b, c)
        partial = sum(1 << t for t in triples(X, add))
        ps = {add[i][j] for i, j in combinations(X, 2)}
        rows = [bits[u] for u in ps]
        for d in range(c+1, n):
            total = partial
            for row in rows:
                total |= row[d]
            size = total.bit_count()
            assert size >= 10
            if size == 10:
                winners.add((*X, d))
            tested += 1
    assert tested == comb(n-2, 4)
    return winners, tested


def six(vector):
    add = addition(11, vector)
    AP, extra = six_models(add)
    assert len(AP) == 7260 and len(extra) == (2904 if vector else 242)
    expected = AP | extra
    actual, tested = normalized_six(add)
    assert actual == {X for X in expected if X[:2] == (0, 1)}
    # In F_11^2 the affine linear group is transitive on distinct ordered
    # pairs. In Z/121 an ordered pair with unit difference can be sent
    # to 0,1. If no such pair exists, a translate lies in 11 Z/121.
    small = 0
    if not vector:
        inside = set()
        for X in combinations(range(0, 121, 11), 6):
            size = len(triples(X, add))
            assert size >= 10
            if size == 10:
                inside.add(X)
            small += 1
        assert small == 462
        assert inside == {X for X in expected if all(x % 11 == 0 for x in X)}
    print("F11^2" if vector else "Z/121", "tested with 0,1", tested,
          "winners with 0,1", len(actual), "extra tests in 11G", small,
          "AP", len(AP), "exceptional", len(extra), "total", len(expected), flush=True)


def four(vector):
    add = addition(7, vector)
    n = len(add)
    # Every four-set has exactly four translates containing 0, counted
    # by translating each of its four distinguished points to zero.
    winners = 0
    for rest in combinations(range(1, n), 3):
        X = (0, *rest)
        values = {add[a][b] for a, b in combinations(X, 2)}
        assert len(values) >= 5
        winners += len(values) == 5
    assert winners*n == 4*n*comb((n-1)//2, 2)
    print("F7^2" if vector else "Z/49", "four-sets containing 0", comb(n-1, 3),
          "winners containing 0", winners, "total", winners*n//4, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for vector in (False, True):
        four(vector)
        six(vector)
