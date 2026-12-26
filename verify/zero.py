"""Test the zero-sum corollary at p = k(m-k)+2.

Search directly for sets avoiding zero, without assuming a progression,
fixing an affine normalization, or calling the classification code.
"""
from math import isqrt


def avoiding(p, k, m):
    # hits[j] is the bit set of all sums of j distinct chosen points.
    # A new point x is forbidden exactly when -x lies in hits[k-1].
    mask = (1 << p) - 1

    def visit(chosen, hits, remaining):
        if len(chosen) == m:
            yield chosen
            return
        while remaining.bit_count() >= m - len(chosen):
            bit = remaining & -remaining
            remaining ^= bit
            x = bit.bit_length() - 1
            if hits[k-1] & (1 << (-x % p)):
                continue
            new = hits[:]
            for j in range(1, k):
                z = hits[j-1]
                new[j] |= ((z << x) & mask) | (z >> (p-x))
            # Send residue y to -y for exclusion from the next choices.
            allowed = remaining
            if new[-1] != hits[-1]:
                allowed &= ~int(f"{new[-1] >> 1:0{p-1}b}"[::-1] + "0", 2)
            # Bit 0 was already processed. The explicit test above is also kept.
            yield from visit(chosen + (x,), new, allowed)

    return set(visit((), [1] + [0]*(k-1), mask))


def dilations(points, p):
    return {tuple(sorted(a*x % p for x in points)) for a in range(1,p)}


def check(p, h):
    assert all(p % a for a in range(2, isqrt(p)+1))
    t = (p-2)//h
    m, k = h+t, min(h, t)
    assert 1 <= h and 1 <= t and h*t+2 == p
    actual = avoiding(p,h,m)
    no_larger = "not tested"
    if p <= 23 or k == 1:
        assert not avoiding(p,h,m+1)
        no_larger = "yes"
    if k == 1:
        assert actual == {tuple(range(1,p))}
        print(p, h, m, 1, "endpoint", 0, no_larger, flush=True)
        return
    centered = dilations([2*i-(m-1) for i in range(m)],p)
    extras = set()
    if (p,h) in {(11,3),(17,3),(17,5)}:
        squares = {x*x % p for x in range(1,p)}
        if p == 11:
            squares.add(0)
        extras = dilations(squares,p)
    assert len(centered) == (p-1)//2 and len(extras) in {0,2}
    assert not centered.intersection(extras)
    assert actual == centered | extras
    assert all(sum(a) % p == 0 for a in actual)
    print(p, h, m, len(actual), len(centered), len(extras), no_larger, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print("p h size avoiders centered_progressions exceptional checked_no_larger")
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        for h in range(1,p-1):
            if (p-2) % h == 0:
                check(p,h)
    for pair in [(29,3), (41,3), (37,5)]:
        check(*pair)
