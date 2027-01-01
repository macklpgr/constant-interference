"""Finite checks of example and field-index conventions. No proof of the limits."""
from itertools import product
from fractions import Fraction
from random import Random

def plus(x, y):
    return tuple(a+b for a,b in zip(x,y))

def example(n):
    # Basis 1, sqrt(2), sqrt(3), sqrt(6).
    def scale(x, h):
        a,b,c,d=x
        if h==1:return x
        if h==2:return (2*b,a,2*d,c)
        if h==3:return (3*c,3*d,a,b)
        raise ValueError(h)
    matrix=[[2,1,0,0,0],[0,3,2,1,0],[1,1,3,0,0],[0,0,1,3,1],[0,0,1,1,3]]
    sets=[{(i,0,0,0) for i in range(n*n)}]*2+[
        {(i,j,0,0) for i,j in product(range(n),repeat=2)}]*3
    sizes=[]
    for i,row in enumerate(matrix):
        others={(0,0,0,0)}
        for j,h in enumerate(row):
            if h and i!=j:
                others={plus(x,scale(y,h)) for x in others for y in sets[j]}
        total={plus(x,scale(y,row[i])) for x in others for y in sets[i]}
        assert len(total)==n*n*len(others)
        assert len(others)<=6*n*n
        sizes.append(len(others))
    return sizes

def dual_test():
    # Q(z,sqrt(2)); each pair (a,b) means a+b sqrt(2) in the standard basis.
    # Multiplication by (a+b sqrt(2))z^l on the dual basis must use the
    # transpose of the standard multiplication matrix and shift index k-l.
    rng=Random(18271)
    def mult(a,b,u,v):
        return (a*u+2*b*v,b*u+a*v)
    for _ in range(200):
        q=[(rng.randrange(-4,5),rng.randrange(-4,5)) for _ in range(4)]
        u=[(rng.randrange(257),rng.randrange(257)) for _ in range(9)]
        for k in range(-3,9):
            direct=(0,0)
            encoded=(0,0)
            for l,(a,b) in enumerate(q):
                if 0<=k+l<len(u):
                    x,y=u[k+l]
                    direct=plus(direct,mult(a,b,Fraction(x,2),Fraction(y,4)))
                    encoded=plus(encoded,(a*x+b*y,2*b*x+a*y))
            assert direct==(Fraction(encoded[0],2),Fraction(encoded[1],4))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    dual_test()
    for n in (2,3,5,8,12):
        print('N',n,'interference alphabet sizes',example(n))
    print('All checks passed.')
