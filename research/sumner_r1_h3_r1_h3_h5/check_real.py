import time, pickle
from collections import Counter
from plans import enumerate_cases, Case
from realizable import realizable
from patterns import gen_patterns
import pureplan

t0 = time.time()
cases = enumerate_cases()
real = [c for c in cases if realizable(c.H, c.P, c.M)]
print('realizable:', len(real), flush=True)
pats = {W: gen_patterns(W) for W in (5,6,7)}
print({W: len(p) for W,p in pats.items()}, flush=True)
for W in (5,6,7):
    tw = time.time()
    bad = []
    for i, c in enumerate(real):
        ok = True
        for p in pats[W]:
            if not pureplan.feasible(c, p, W):
                ok = False
                break
        if not ok:
            bad.append(c)
        if (i+1) % 200 == 0:
            print(f'  W={W} {i+1}/{len(real)} bad={len(bad)} {time.time()-tw:.1f}s', flush=True)
    print(f'W={W}: bad {len(bad)}/{len(real)} time {time.time()-tw:.1f}s', flush=True)
    pickle.dump([(c.H.canon(), sorted(c.P), sorted(c.M), sorted(c.H.arcs)) for c in bad],
                open(f'bad_W{W}.pkl','wb'))
print('total', time.time()-t0, flush=True)
