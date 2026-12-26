"""Two explicit row witnesses for each residual rank calculation, in exact arithmetic."""
from math import factorial, prod, gcd
from itertools import combinations

# k, l, s, I, J, (x_I, y_I), (x_J, y_J), signed determinant, large part
WITNESSES = (
    (3,3,4,"125","035",(6,0),(5,-55),-330,11),
    (3,3,5,"034","025",(2,170),(3,171),-168,1),
    (3,4,5,"136","046",(35,1001),(14,-364),-26754,1),
    (3,4,6,"234","126",(5,1079),(10,2354),980,1),
    (3,5,7,"245","236",(42,35700),(56,49232),68544,17),
    (3,6,7,"248","158",(990,947682),(693,659889),-3453516,1),
    (4,4,5,"1457","1367",(1188,141984),(1320,138720),-22619520,1),
    (4,4,6,"0457","0367",(210,60452),(252,75208),559776,1),
    (4,4,7,"1257","0267",(216,-421056),(84,-172992),-1997568,1),
)


def coefficient(t, rows):
    num = factorial(t)*prod(b-a for a,b in combinations(rows,2))
    den = prod(map(factorial,rows))
    value, rem = divmod(num,den)
    assert not rem
    return value


def row(k,l,s,word):
    I = tuple(map(int,word))
    w,d = k*l,s+1
    assert len(I) == k and tuple(sorted(set(I))) == I and max(I) < k+l
    assert sum(I) == w-s+k*(k-1)//2
    return (coefficient(w-s,I),
            sum(coefficient(w+1,I[:i]+(r+d,)+I[i+1:])
                for i,r in enumerate(I) if r >= k+l-d))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for k,l,s,I,J,u,v,delta,residual in WITNESSES:
        x,y = row(k,l,s,I)
        a,b = row(k,l,s,J)
        assert (x,y) == u and (a,b) == v and x*b-a*y == delta != 0
        z = abs(delta)
        while (factor := gcd(z,factorial(k*l+1))) > 1:
            z //= factor
        assert z == residual
        print((k,l,s), I, J, delta, z)
