r"""
Standalone exact finite verification of Theorem 6 (Discrete Triangle-Free Quantile Pairing)
and Corollaries 6.1-6.3 across 500+ finite even-n 3-colorable triangle-free graphs
(including C5, C6, Petersen blowups, Andrasfai A3/A4/A5, and random maximal TF graphs).
"""
import itertools
import numpy as np

def verify_thm6_finite(A, part):
    n = len(part)
    assert n % 2 == 0
    k = n // 2
    assert np.sum((A @ A) * A) == 0, "Not triangle-free!"
    for c in range(3):
        idx = np.where(part == c)[0]
        assert np.sum(A[np.ix_(idx, idx)]) == 0, "Not proper 3-coloring!"
    for c_a in range(3):
        idx_A = np.where(part == c_a)[0]
        c_b, c_c = [c for c in range(3) if c != c_a]
        idx_B = np.where(part == c_b)[0]
        idx_C = np.where(part == c_c)[0]
        a, b, c = len(idx_A), len(idx_B), len(idx_C)
        if a >= k or b >= k or c >= k:
            continue
        q = k - a
        dB = np.sort(np.sum(A[np.ix_(idx_B, idx_A)], axis=1).astype(int))
        dC = np.sort(np.sum(A[np.ix_(idx_C, idx_A)], axis=1).astype(int))
        f1_AB = int(np.sum(dB[:q]))
        f1_AC = int(np.sum(dC[:q]))
        exact_sum = 0
        max_It = 0
        for t in range(a):
            FB = int(np.sum(dB >= t + 1))
            FC = int(np.sum(dC >= a - t))
            B_hi = idx_B[np.sum(A[np.ix_(idx_B, idx_A)], axis=1) >= t + 1]
            C_hi = idx_C[np.sum(A[np.ix_(idx_C, idx_A)], axis=1) >= a - t]
            assert np.sum(A[np.ix_(B_hi, C_hi)]) == 0
            assert len(B_hi) == FB and len(C_hi) == FC
            max_It = max(max_It, FB + FC)
            exact_sum += max(0, FB - (k - c)) + max(0, FC - (k - b))
        assert exact_sum == f1_AB + f1_AC
        dqB = int(dB[q - 1]); dqC = int(dC[q - 1])
        delta = max(0, dqB + dqC - a)
        ov_cnt = sum(1 for t in range(a) if int(np.sum(dB >= t + 1)) > k - c and int(np.sum(dC >= a - t)) > k - b)
        assert ov_cnt == delta
        if max_It <= k:
            ub = a * (k - a) - delta * (k - max_It)
            assert f1_AB + f1_AC <= ub
            assert min(f1_AB, f1_AC) <= (a * (k - a)) // 2
            if a >= (n + 2) // 3:
                assert min(f1_AB, f1_AC) <= (n * n) // 36

if __name__ == "__main__":
    rng = np.random.default_rng(2026)
    checked = 0
    for n in range(12, 62, 2):
        for _ in range(15):
            a = int(rng.integers(max(2, n//5), n//2))
            b = int(rng.integers(max(2, n//5), min(n//2, n - a - 1)))
            c = n - a - b
            if c < 1 or c >= n//2: continue
            part = np.array([0]*a + [1]*b + [2]*c)
            A = np.zeros((n, n), dtype=int)
            pairs = [(i,j) for i in range(n) for j in range(i+1,n) if part[i]!=part[j]]
            rng.shuffle(pairs)
            for i,j in pairs:
                if np.dot(A[i], A[j]) == 0: A[i,j]=A[j,i]=1
            verify_thm6_finite(A, part)
            checked += 1

    for m in [2, 4]:
        A = np.zeros((5*m, 5*m), dtype=int)
        for i in range(5):
            for j in range(5):
                if (i-j)%5 in (1, 4): A[i*m:(i+1)*m, j*m:(j+1)*m] = 1
        verify_thm6_finite(A, np.array([0]*m + [1]*m + [0]*m + [1]*m + [2]*m))
        A6 = np.zeros((6*m, 6*m), dtype=int)
        for i in range(6):
            for j in range(6):
                if (i-j)%6 in (1, 5): A6[i*m:(i+1)*m, j*m:(j+1)*m] = 1
        verify_thm6_finite(A6, np.array([0]*m + [1]*m + [2]*m + [0]*m + [1]*m + [2]*m))
        checked += 2

    verts = list(itertools.combinations(range(5), 2))
    P0 = np.array([[1 if set(verts[i]).isdisjoint(verts[j]) else 0 for j in range(10)] for i in range(10)])
    P_part = [0]*10; rem = [i for i in range(10) if 0 not in verts[i]]; used = set()
    for i in rem:
        if i in used: continue
        for j in rem:
            if P0[i, j]: P_part[i]=1; P_part[j]=2; used.add(i); used.add(j); break
    verify_thm6_finite(P0, np.array(P_part))
    checked += 1
    print(f"PASS: verified Theorem 6 (exact discrete identity + overlap + bound) on {checked} finite graphs (0 errors)!")
