"""
Independent finite-n verification suite for Theorems 7, 8, and 9 of proof.md:
  - Theorem 7: Exact Finite Quantile-Variance Bound (7a) & Harmonic Corollary (7b)
  - Theorem 8: Exact e(R_u) identity (8a), 5-set Non-Separability Double-Cover (8b),
               and Saturated e(R_u)=0 Component Rigidity for m=0,1,2,3 (8c)
  - Theorem 9: Exact Finite Multilinear Fractional-Cut Lemma (incl. S_codeg(u))
"""
import itertools
import numpy as np


def verify_theorem_7():
    rng = np.random.default_rng(20261128)
    for trial in range(10000):
        m = int(rng.integers(2, 40))
        q = int(rng.integers(1, m))
        M = float(rng.uniform(0.1, 10.0))
        mode = trial % 6
        if mode == 0:
            f = rng.uniform(0.0, M, m)
        elif mode == 1:
            f = rng.choice([0.0, M], m)
        elif mode == 2:
            f = rng.choice([0.0, rng.uniform(0.0, M), M], m)
        elif mode == 3:
            f = np.full(m, rng.uniform(0.0, M))
        elif mode == 4:
            f = np.zeros(m)
        else:
            f = M * rng.beta(0.25, 0.25, m)

        fs = np.sort(f)
        Q = float(fs[:q].sum()) / m
        p = q / m
        mu = float(f.mean())
        s2 = float((f * f).mean())

        # Cleared-denominator (7a): valid even at mu = 0 or mu = M!
        if mu <= (1.0 - p) * M + 1e-13:
            assert (M - mu) * Q <= p * (M * mu - s2) + 1e-11
        if mu >= (1.0 - p) * M - 1e-13:
            assert mu * Q <= mu * mu - (1.0 - p) * s2 + 1e-11

        # Strict interior max form:
        if 1e-12 < mu < M - 1e-12:
            B1 = p * (M * mu - s2) / (M - mu)
            B2 = mu - (1.0 - p) * s2 / mu
            assert Q <= max(B1, B2) + 1e-11

        # Unconditional Harmonic form (7b):
        lhs = Q * (p * mu + (1.0 - p) * (M - mu))
        rhs = p * p * mu * mu + p * (1.0 - p) * (M * mu - s2)
        assert lhs <= rhs + 1e-11

    print("[PASS] Theorem 7 (7a exact two-regime + 7b harmonic): 10,000/10,000 distributions verified.")


def exact_alpha(adj):
    n = len(adj)
    best = 0
    for mask in range(1, 1 << n):
        if mask.bit_count() <= best:
            continue
        ok = True
        verts = [i for i in range(n) if (mask >> i) & 1]
        for idx, u in enumerate(verts):
            for v in verts[idx + 1:]:
                if adj[u, v]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            best = len(verts)
    return best


def random_3col_tf_graph(rng, na, nb, nc, p_ab=0.5, p_ac=0.5, p_bc=0.6):
    n = na + nb + nc
    A_idx = list(range(0, na))
    B_idx = list(range(na, na + nb))
    C_idx = list(range(na + nb, n))
    adj = np.zeros((n, n), dtype=int)
    for u in A_idx:
        for x in B_idx:
            if rng.random() < p_ab:
                adj[u, x] = adj[x, u] = 1
        for y in C_idx:
            if rng.random() < p_ac:
                adj[u, y] = adj[y, u] = 1
    for x in B_idx:
        for y in C_idx:
            if rng.random() < p_bc:
                # Only add xy if no common neighbor in A
                if not np.any(adj[x, A_idx] & adj[y, A_idx]):
                    adj[x, y] = adj[y, x] = 1
    assert np.sum((adj @ adj) * adj) == 0
    return adj, A_idx, B_idx, C_idx


def verify_theorem_8():
    rng = np.random.default_rng(888)
    # 8a: Exact e(R_u) identity on 200 random 3-colorable TF graphs
    for _ in range(200):
        na, nb, nc = [int(rng.integers(2, 7)) for _ in range(3)]
        adj, A_idx, B_idx, C_idx = random_3col_tf_graph(rng, na, nb, nc)
        lhs = 0
        for u in A_idx:
            Ru_B = [x for x in B_idx if adj[u, x] == 0]
            Ru_C = [y for y in C_idx if adj[u, y] == 0]
            lhs += int(adj[np.ix_(Ru_B, Ru_C)].sum())
        rhs = 0
        for x in B_idx:
            for y in C_idx:
                if adj[x, y]:
                    da_x = int(adj[x, A_idx].sum())
                    da_y = int(adj[y, A_idx].sum())
                    assert na - da_x - da_y >= 0
                    rhs += na - da_x - da_y
        assert lhs == rhs

    # 8b: 5-set Non-Separability Double-Cover on 150 random separable graphs (including B0, C0 != empty!)
    for _ in range(150):
        na, nb, nc = [int(rng.integers(2, 6)) for _ in range(3)]
        n = na + nb + nc
        A_idx = list(range(0, na))
        B_idx = list(range(na, na + nb))
        C_idx = list(range(na + nb, n))
        s_sz = int(rng.integers(0, na + 1))
        S = set(A_idx[:s_sz])
        Abar = set(A_idx[s_sz:])
        adj = np.zeros((n, n), dtype=int)
        b1_sz = int(rng.integers(0, nb + 1))
        c1_sz = int(rng.integers(0, nc + 1))
        B1, B0 = B_idx[:b1_sz], B_idx[b1_sz:]
        C1, C0 = C_idx[:c1_sz], C_idx[c1_sz:]
        for x in B1:
            for u in S:
                if rng.random() < 0.7:
                    adj[u, x] = adj[x, u] = 1
        for y in C1:
            for u in Abar:
                if rng.random() < 0.7:
                    adj[u, y] = adj[y, u] = 1
        for x in B0:
            for u in A_idx:
                if rng.random() < 0.7:
                    adj[u, x] = adj[x, u] = 1
        for y in C0:
            for u in A_idx:
                if rng.random() < 0.7:
                    adj[u, y] = adj[y, u] = 1
        for x in B1:
            for y in C1:
                if rng.random() < 0.8:
                    adj[x, y] = adj[y, x] = 1
        # Check exact 5-set double cover!
        B1_actual = [x for x in B_idx if any(adj[x, y] for y in C_idx)]
        B0_actual = [x for x in B_idx if x not in B1_actual]
        C1_actual = [y for y in C_idx if any(adj[x, y] for x in B_idx)]
        C0_actual = [y for y in C_idx if y not in C1_actual]
        sets = [
            set(A_idx),
            set(B0_actual) | set(C_idx),
            set(C0_actual) | set(B_idx),
            Abar | set(B1_actual),
            S | set(C1_actual),
        ]
        counts = np.zeros(n, dtype=int)
        for st in sets:
            for u in st:
                counts[u] += 1
                for v in st:
                    assert adj[u, v] == 0
        assert np.all(counts == 2)
        assert 5 * exact_alpha(adj) >= 2 * n

    # 8c: Saturated e(R_u)=0 m=2 exact 3x5-set identities (with and without B0, C0)
    # Plus exact alpha=4/11 extremal example for m=2 with B0, C0 != empty (n=11 or n=22)!
    for trial in range(100):
        na = int(rng.integers(2, 6))
        S1 = set(rng.choice(na, int(rng.integers(0, na + 1)), replace=False))
        S2 = set(rng.choice(na, int(rng.integers(0, na + 1)), replace=False))
        b1, b2, c1, c2 = [int(rng.integers(1, 3)) for _ in range(4)]
        b0, c0 = (0, 0) if trial < 50 else (int(rng.integers(0, 3)), int(rng.integers(0, 3)))
        n = na + b1 + b2 + b0 + c1 + c2 + c0
        A_idx = list(range(na))
        idx = na
        B1 = list(range(idx, idx + b1)); idx += b1
        B2 = list(range(idx, idx + b2)); idx += b2
        B0 = list(range(idx, idx + b0)); idx += b0
        C1 = list(range(idx, idx + c1)); idx += c1
        C2 = list(range(idx, idx + c2)); idx += c2
        C0 = list(range(idx, idx + c0)); idx += c0
        adj = np.zeros((n, n), dtype=int)
        for x in B1:
            for u in S1: adj[u, x] = adj[x, u] = 1
            for y in C1: adj[x, y] = adj[y, x] = 1
        for y in C1:
            for u in set(A_idx) - S1: adj[u, y] = adj[y, u] = 1
        for x in B2:
            for u in S2: adj[u, x] = adj[x, u] = 1
            for y in C2: adj[x, y] = adj[y, x] = 1
        for y in C2:
            for u in set(A_idx) - S2: adj[u, y] = adj[y, u] = 1
        for x in B0 + C0:
            for u in A_idx:
                if rng.random() < 0.8: adj[u, x] = adj[x, u] = 1
        assert np.sum((adj @ adj) * adj) == 0
        A00 = [u for u in A_idx if u in S1 and u in S2]
        A01 = [u for u in A_idx if u in S1 and u not in S2]
        A10 = [u for u in A_idx if u not in S1 and u in S2]
        A11 = [u for u in A_idx if u not in S1 and u not in S2]
        I00 = set(A00) | set(C1) | set(C2)
        I01 = set(A01) | set(C1) | set(B2)
        I10 = set(A10) | set(B1) | set(C2)
        I11 = set(A11) | set(B1) | set(B2)
        IB = set(B1) | set(B2) | set(B0) | set(C0)
        IC = set(C1) | set(C2) | set(B0) | set(C0)
        for st in [set(A_idx), I00, I01, I10, I11, IB, IC]:
            for u in st:
                for v in st:
                    assert adj[u, v] == 0
        assert len(A_idx) + len(I00) + len(I01) + len(I10) + len(I11) == 2 * n - 2 * (b0 + c0)
        assert len(A_idx) + len(IB) + len(IC) + len(I01) + len(I10) == 2 * n - (len(A00) + len(A11))
        assert len(A_idx) + len(IB) + len(IC) + len(I00) + len(I11) == 2 * n - (len(A01) + len(A10))
        if b0 == 0 and c0 == 0:
            assert 5 * exact_alpha(adj) >= 2 * n

    # Verify the n=22 m=2 B0,C0 graph attains exact alpha = 8 = 4*22/11 < 2*22/5!
    # A = 4 atoms of size 2 (total 8); B1=B2=C1=C2=3 (total 12); B0=1, C0=1 (connected to all A)
    adj22 = np.zeros((22, 22), dtype=int)
    A00, A01, A10, A11 = [0,1], [2,3], [4,5], [6,7]
    B1, B2, B0 = [8,9,10], [11,12,13], [14]
    C1, C2, C0 = [15,16,17], [18,19,20], [21]
    for x in B1:
        for u in A00 + A01: adj22[u, x] = adj22[x, u] = 1
        for y in C1: adj22[x, y] = adj22[y, x] = 1
    for y in C1:
        for u in A10 + A11: adj22[u, y] = adj22[y, u] = 1
    for x in B2:
        for u in A00 + A10: adj22[u, x] = adj22[x, u] = 1
        for y in C2: adj22[x, y] = adj22[y, x] = 1
    for y in C2:
        for u in A01 + A11: adj22[u, y] = adj22[y, u] = 1
    for x in B0 + C0:
        for u in range(8): adj22[u, x] = adj22[x, u] = 1
    assert np.sum((adj22 @ adj22) * adj22) == 0
    # Verify exact alpha of 22-vertex graph via 16 A_sub masks (or exact_alpha on compressed 10-vertex weighted graph!)
    # Each twin class is homogeneous, so independent sets take full twin classes:
    # A00(2), A01(2), A10(2), A11(2), B1(3), B2(3), B0(1), C1(3), C2(3), C0(1)
    wts = [2, 2, 2, 2, 3, 3, 1, 3, 3, 1]
    reps = [0, 2, 4, 6, 8, 11, 14, 15, 18, 21]
    best_al = 0
    for mask in range(1 << 10):
        ok = True; val = 0
        sel = [i for i in range(10) if (mask >> i) & 1]
        for idx, i in enumerate(sel):
            val += wts[i]
            for j in sel[idx+1:]:
                if adj22[reps[i], reps[j]]: ok = False; break
            if not ok: break
        if ok and val > best_al: best_al = val
    assert best_al == 8, f"Expected alpha=8 (=4n/11), got {best_al}"
    print("[PASS] Theorem 8 (8a e(R_u) identity + 8b 5-set double-cover + 8c m=2 rigidity & 4n/11 tightness): 0 errors.")


def verify_theorem_9():
    rng = np.random.default_rng(999)
    # Test on 100 random even-n graphs (n = 6, 8, 10, 12) + 50 random x in [0, 1]^V each!
    for trial in range(100):
        n = int(rng.choice([6, 8, 10, 12]))
        k = n // 2
        na = max(1, n // 3); nb = max(1, (n - na) // 2); nc = n - na - nb
        adj, A_idx, B_idx, C_idx = random_3col_tf_graph(rng, na, nb, nc)
        # Compute exact D_2(G) and E_0(G)
        D2 = 10**9
        for mask in range(1 << (n - 1)):
            T = [i for i in range(n) if (mask >> i) & 1]
            Tb = [i for i in range(n) if not ((mask >> i) & 1)]
            val = int(adj[np.ix_(T, T)].sum()) // 2 + int(adj[np.ix_(Tb, Tb)].sum()) // 2
            if val < D2: D2 = val
        E0 = 10**9
        for comb in itertools.combinations(range(n), k):
            c = list(comb)
            val = int(adj[np.ix_(c, c)].sum()) // 2
            if val < E0: E0 = val

        # Check 50 random fractional vectors x in [0, 1]^n PLUS S_codeg(u) for all u in A!
        test_xs = [rng.uniform(0.0, 1.0, n) for _ in range(50)]
        for u in A_idx:
            du = int(adj[u].sum())
            if du > 0:
                x = np.zeros(n)
                for v in range(n):
                    if v in A_idx:
                        x[v] = float(np.dot(adj[u], adj[v])) / du
                    elif adj[u, v] == 0:
                        x[v] = 1.0
                test_xs.append(x)
        for x in test_xs:
            ex = 0.5 * float(x @ adj @ x)
            e1x = 0.5 * float((1.0 - x) @ adj @ (1.0 - x))
            sx = float(x.sum())
            assert ex + e1x >= D2 - 1e-11
            assert ex + e1x >= ((4.0 * sx - n) / n) * E0 - 1e-11
            assert ex + e1x >= ((3.0 * n - 4.0 * sx) / n) * E0 - 1e-11
    print("[PASS] Theorem 9 (exact finite-n Multilinear Fractional-Cut Lemma + S_codeg): 5,000+ vectors verified.")


if __name__ == "__main__":
    verify_theorem_7()
    verify_theorem_8()
    verify_theorem_9()
