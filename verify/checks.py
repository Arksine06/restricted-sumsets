"""Compare the typeset tables with the input data and run every finite test."""
from itertools import combinations
from pathlib import Path
import re
import subprocess
import sys

from certificates import DUALS
from minors import WITNESSES

HERE = Path(__file__).resolve().parent


def tables():
    text = (HERE.parent / "paper/certificates.tex").read_text(encoding="utf8")
    data = re.findall(r"\\midrule\s*(.*?)\s*\\bottomrule", text, re.S)
    assert len(data) == 3
    def rows(tab):
        for line in tab.strip().splitlines():
            cells = line.split("&")
            yield [re.sub(r"\\[()\\]|\s+", "", a) for a in cells]
    def nums(s):
        return tuple(map(int, s.strip("()").split(",")))
    small = [((*nums(shape), int(s)), (list(nums(vec)), int(target)))
             for shape, s, vec, target in rows(data[0])]
    assert len(small) == len(DUALS) and dict(small) == DUALS
    minors = [(*nums(shape), I, J, nums(u), nums(v), int(d), int(rest))
              for shape, I, J, u, v, d, rest in rows(data[1])]
    assert tuple(minors) == WITNESSES
    print("Matched 7 functionals and 9 minors to the manuscript.")
    for p, n, total, missing, ap, extra, winners in rows(data[2]):
        p, n = int(p), int(n)
        squares = {x*x % p for x in range(1, p)}
        if p == 11:
            squares.add(0)
        centered = {2*i-(n-1) for i in range(n)}
        def dilates(S):
            return {tuple(sorted(a*x % p for x in S)) for a in range(1,p)}
        actual = {X for X in combinations(range(p), n)
                  if all(sum(U) % p for U in combinations(X, 3))}
        A, B = dilates(centered), dilates(squares)
        assert A.isdisjoint(B) and actual == A | B
        assert missing == f"{len(A)}+{len(B)}"
        assert int(ap) == p*len(A) and int(extra) == p*len(B)
        assert int(winners) == p*len(actual)
        assert int(total) == sum(1 for _ in combinations(range(p), n))
        print("Matched finite row", p, n, total, missing, ap, extra, winners)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    if sys.version_info < (3,10):
        raise RuntimeError("Use Python 3.10 or later")
    tables()
    for program in ("certificates", "minors", "zero", "groups"):
        print("Checking", program, flush=True)
        subprocess.run([sys.executable, "-B", str(HERE / (program+".py"))], check=True)
    print("PASS: finite checks and manuscript tables")


if __name__ == "__main__":
    main()
