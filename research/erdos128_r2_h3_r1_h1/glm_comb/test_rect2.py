"""Rectangular configuration: all d_I(B) = a/2, all d_I(C) = a/2 (the extremal
level-set configuration).  Is it realisable with alpha = a < 2n/5 ?"""
import numpy as np

def alpha_mask(A):
    n = A.shape[0]
    nb = [0]*n
    for i in range(n):
        for j in range(n):
            if A[i,j]: nb[i] |= 1 << j
    best = [0]
    def rec(avail, cur):
        if cur + avail.bit_count() <= best[0]: return
        if avail == 0:
            best[0] = max(best[0], cur); return
        v = -1; dmax = -1
        m = avail
        while m:
            i = (m & -m).bit_length()-1
            d = (nb[i] & avail).bit_count()
            if d > dmax: dmax, v = d, i
            m &= m-1
        rec(avail & ~nb[v] & ~(1 << v), cur+1)
        rec(avail & ~(1 << v), cur)
    rec((1<<n)-1, 0)
    return best[0]

rng = np.random.default_rng(1)
worst = (-1, None); found = 0; cnt = 0
for trial in range(4000):
    a = int(rng.choice([8, 10, 12, 14, 16]))
    b = int(rng.integers(max(2, a//2), a+1))
    c = int(rng.integers(max(2, a//2), a+1))
    n = a+b+c
    if n % 2 or n > 30 or not (n/3 <= a < 0.4*n + 0.5): continue
    k = n//2; q = k-a
    A = np.zeros((n,n), dtype=np.int8)
    S = [set(rng.choice(a, size=a//2, replace=False).tolist()) for _ in range(b)]
    T = [set(rng.choice(a, size=a//2, replace=False).tolist()) for _ in range(c)]
    for vi, v in enumerate(range(a, a+b)):
        for u in S[vi]: A[v,u] = A[u,v] = 1
    for yi, y in enumerate(range(a+b, n)):
        for u in T[yi]: A[y,u] = A[u,y] = 1
    for vi, v in enumerate(range(a, a+b)):
        for yi, y in enumerate(range(a+b, n)):
            if S[vi].isdisjoint(T[yi]): A[v,y] = A[y,v] = 1
    al = alpha_mask(A)
    dI = [sum(A[v,u] for u in range(a)) for v in range(n)]
    dB = np.sort(dI[a:a+b]); dC = np.sort(dI[a+b:n])
    if len(dB) < q or len(dC) < q: continue
    val = min(dB[:q].sum(), dC[:q].sum()); E0 = n*n/50
    cnt += 1
    if val/E0 > worst[0]: worst = (val/E0, (a,b,c,al,val))
    if 5*al < 2*n and val > E0:
        found += 1
        if found <= 4:
            print(f"VIOLATION of Conjecture F: a,b,c={a,b,c} alpha={al} (alpha/n={al/n:.3f}) "
                  f"minSigma={val} E0={E0:.1f} ratio={val/E0:.3f}")
print("tested", cnt, " worst minSigma/E0 =", round(worst[0],3), " at (a,b,c,alpha,val):", worst[1])
print("H1-feasible (alpha<2n/5) violations:", found)

# worst ratio among alpha < 2n/5 realisations only
rng = np.random.default_rng(7)
worst_h1 = (-1, None); cnt2 = 0
for trial in range(6000):
    a = int(rng.choice([8, 10, 12, 14, 16, 18, 20]))
    b = int(rng.integers(max(2, a//2), a+1))
    c = int(rng.integers(max(2, a//2), a+1))
    n = a+b+c
    if n % 2 or n > 34 or not (n/3 <= a < 0.4*n + 0.5): continue
    k = n//2; q = k-a
    A = np.zeros((n,n), dtype=np.int8)
    S = [set(rng.choice(a, size=a//2, replace=False).tolist()) for _ in range(b)]
    T = [set(rng.choice(a, size=a//2, replace=False).tolist()) for _ in range(c)]
    for vi, v in enumerate(range(a, a+b)):
        for u in S[vi]: A[v,u] = A[u,v] = 1
    for yi, y in enumerate(range(a+b, n)):
        for u in T[yi]: A[y,u] = A[u,y] = 1
    for vi, v in enumerate(range(a, a+b)):
        for yi, y in enumerate(range(a+b, n)):
            if S[vi].isdisjoint(T[yi]): A[v,y] = A[y,v] = 1
    al = alpha_mask(A)
    if 5*al >= 2*n: continue
    dI = [sum(A[v,u] for u in range(a)) for v in range(n)]
    dB = np.sort(dI[a:a+b]); dC = np.sort(dI[a+b:n])
    if len(dB) < q or len(dC) < q: continue
    val = min(dB[:q].sum(), dC[:q].sum()); E0 = n*n/50
    cnt2 += 1
    if val/E0 > worst_h1[0]: worst_h1 = (val/E0, (a,b,c,al,val))
print("alpha<2n/5 realisations:", cnt2, " worst minSigma/E0 =", round(worst_h1[0],4), " at", worst_h1[1])
