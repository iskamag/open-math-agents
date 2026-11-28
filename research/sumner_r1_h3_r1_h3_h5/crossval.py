"""Cross-validate the realisability filter against brute-force heart search."""
import itertools, time
from core import DTree, hearts_of_size, NKE5Tree
from plans import enumerate_cases
from realizable import realizable

cases = enumerate_cases()
t0 = time.time()
mism = 0
for c in cases:
    P, M = c.P, c.M
    maskverts = sorted(P | M)
    ok5 = False
    profs = list(itertools.product([1, 2, 3], repeat=2 * len(maskverts)))[:81]
    for pr in profs:
        a = [0]*5; b = [0]*5
        for i, v in enumerate(maskverts):
            if v in P: b[v] = pr[2*i]      # out-leaves = A-children
            if v in M: a[v] = pr[2*i+1]    # in-leaves = B-parents
        k = sum(a) + sum(b)
        if k < 5 and maskverts:
            v0 = maskverts[0]
            if v0 in P: b[v0] += 5 - k
            else: a[v0] += 5 - k
        k = sum(a) + sum(b)
        if k < 5: continue
        tr = NKE5Tree(c.H, tuple(a), tuple(b))
        D = tr.build()
        best = 99
        for h in range(1, 6):
            if hearts_of_size(D, h):
                best = h; break
        if best == 5:
            ok5 = True; break
    r = realizable(c.H, c.P, c.M)
    if r != ok5:
        mism += 1
        if mism < 5:
            print('MISMATCH', c.key(), 'filter', r, 'brute', ok5)
print('checked', len(cases), 'mismatches', mism, 'time %.1fs' % (time.time() - t0))
