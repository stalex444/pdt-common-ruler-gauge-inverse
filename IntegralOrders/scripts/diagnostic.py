"""Independent finite matrix checks. Requires SymPy, outside the Lean proof."""
from math import gcd, prod
from sympy import Matrix, eye, kronecker_product as kron, ZZ
from sympy.matrices.normalforms import hermite_normal_form as hermite
from sympy.matrices.normalforms import smith_normal_form as smith

r = kron(Matrix([[0,0,1],[1,0,1],[0,1,0]]), eye(4))
q = kron(eye(3), Matrix([[0,0,0,1],[1,0,0,1],[0,1,0,0],[0,0,1,0]]))
I = eye(12)
U = r*q
E = U**15
W = r**3*(q-I)*q**-4
T = r**17*(q-I)**3*q**-5
assert r**3 == r+I and q**4 == q+I
assert E*W**6*r == T**2*q
assert all(abs(g.det()) == 1 for g in [r,q,U,E,W,T])

for name, a, b in [('EW',E,W), ('ET',E,T), ('WT',W,T), ('UW',U,W)]:
    def degree(d):
        return Matrix.hstack(*[(a**i*b**(k-i))[:,0] for k in range(d+1) for i in range(k+1)])
    short = hermite(degree(4))
    L = hermite(degree(5))
    assert hermite(L.row_join(a*L).row_join(b*L)) == L
    B = Matrix([[1,0,0,0],[0,4,0,2],[0,0,2,0],[0,0,0,2]])
    assert L == (kron(eye(3),B) if name == 'EW' else I)
    diagonal = [abs(int(z)) for z in smith(L,domain=ZZ).diagonal()]
    print(name, 'degree 4 and 5 indices', short.det(), L.det(), 'invariants', diagonal)
    assert short.det() == {'EW':8192,'ET':4,'WT':4,'UW':2}[name]
    if name == 'EW':
        for m in range(257):
            assert prod(gcd(m,d) for d in diagonal) == gcd(4,m)**3*gcd(2,m)**6

v = I[:,0]
for p in range(316):
    assert (all(v[i] % 2 == 0 for i in range(12) if i % 4)) == (p % 15 == 0)
    v = U*v % 2
print('All independent checks passed.')
