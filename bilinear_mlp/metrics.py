"""Exact algebraic curvature & Jordan-defect diagnostics for 3-tensors."""
from __future__ import annotations

import numpy as np


def symmetrize3(A: np.ndarray) -> np.ndarray:
    """Project an (m, m, m) tensor onto Sym^3(R^m) under Frobenius inner product."""
    return (
        A
        + A.transpose(0, 2, 1)
        + A.transpose(1, 0, 2)
        + A.transpose(1, 2, 0)
        + A.transpose(2, 0, 1)
        + A.transpose(2, 1, 0)
    ) / 6.0


def bilinear_layer_tensor(W: np.ndarray, V: np.ndarray, D: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Extract the (m, m, m) tensor A of f(x) = D ((Wx) * (Vx)) (sym in last 2 axes)
    and its totally symmetric projection T in Sym^3(R^m).
    W, V: (h, m), D: (m, h).
    """
    raw = np.einsum("ar,rb,rc->abc", D, W, V)
    A = 0.5 * (raw + raw.transpose(0, 2, 1))
    T = symmetrize3(A)
    return A, T


def kn_id(S: np.ndarray) -> np.ndarray:
    """Kulkarni-Nomizu product S wedge I matching HarmonicCubic.Defs.knId."""
    m = S.shape[0]
    I = np.eye(m)
    return (
        np.einsum("ai,bj->abij", S, I)
        - np.einsum("aj,bi->abij", S, I)
        + np.einsum("ai,bj->abij", I, S)
        - np.einsum("aj,bi->abij", I, S)
    )


def analyze_tensor(A: np.ndarray, n_jordan_samples: int = 96, seed: int = 0) -> dict:
    """Compute exact Weyl-Ricci-scalar curvature decomposition and Jordan defect.

    A may be any (m, m, m) tensor; diagnostics are computed on its normalized
    totally symmetric part T = sym(A) / ||sym(A)||_F, and sym_frac reports
    ||sym(A)||_F^2 / ||A||_F^2.
    """
    m = A.shape[0]
    norm_A_sq = float(np.sum(A * A))
    Ts = symmetrize3(A)
    norm_T_sq = float(np.sum(Ts * Ts))
    if norm_A_sq < 1e-24 or norm_T_sq < 1e-24:
        return {"m": m, "degenerate": True, "sym_frac": 0.0}
    sym_frac = norm_T_sq / norm_A_sq
    T = Ts / np.sqrt(norm_T_sq)

    h = np.einsum("aat->t", T)
    h2 = float(np.sum(h * h))
    s = h2 - 1.0  # scalar curvature = ||h||^2 - ||T||_F^2

    G = np.einsum("abi,abj->ij", T, T)
    G_eigs = np.linalg.eigvalsh(0.5 * (G + G.T))
    gram_norm_sq = float(np.sum(G * G))
    eff_rank = 1.0 / max(gram_norm_sq, 1e-30)

    # Curvature R_{abij} = [M_a, M_b]_{ij}
    P = np.tensordot(T, T, axes=([2], [1]))  # (a, i, b, j)
    R = (P - P.transpose(2, 1, 0, 3)).transpose(0, 2, 1, 3)
    L = 0.5 * float(np.sum(R * R))

    I = np.eye(m)
    const_curv = np.einsum("ai,bj->abij", I, I) - np.einsum("aj,bi->abij", I, I)
    ric = np.einsum("abab->b", np.zeros((1, 1, 1, 1))) if False else np.einsum("a,aij->ij", h, T) - G
    ric0 = ric - (s / m) * I

    scalar_part = (s * s) / (m * (m - 1.0))
    if m >= 3:
        ric_part = (2.0 / (m - 2.0)) * float(np.sum(ric0 * ric0))
        W = R - (1.0 / (m - 2.0)) * kn_id(ric0) - (s / (m * (m - 1.0))) * const_curv
        weyl_part = 0.5 * float(np.sum(W * W))
    else:
        ric_part = 0.0
        weyl_part = 0.0

    # Verify Lean-proved exact identity L = weyl_part + ric_part + scalar_part
    err = abs(L - (weyl_part + ric_part + scalar_part))
    assert err < 1e-11 * max(1.0, L), f"Curvature identity residual too large: {err}"

    if L > 1e-14:
        f_weyl = weyl_part / L
        f_ric = ric_part / L
        f_scalar = scalar_part / L
    else:
        f_weyl = f_ric = f_scalar = 0.0

    # Scale- and O(m)-invariant Jordan identity defect: [M_x, M_{x*x}] = 0
    rng = np.random.default_rng(seed)
    X = rng.standard_normal((n_jordan_samples, m))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    Y = rng.standard_normal((n_jordan_samples, m))
    Y /= np.linalg.norm(Y, axis=1, keepdims=True)
    Mx = np.einsum("ka,aij->kij", X, T)
    My = np.einsum("ka,aij->kij", Y, T)
    X2 = np.einsum("kij,kj->ki", Mx, X)
    Mx2 = np.einsum("ka,aij->kij", X2, T)
    comm_j = Mx @ Mx2 - Mx2 @ Mx
    comm_xy = Mx @ My - My @ Mx
    x2_sq = np.sum(X2 * X2, axis=1)
    num_j = float(np.mean(np.sum(comm_j * comm_j, axis=(1, 2))))
    den_j = float(np.mean(np.sum(comm_xy * comm_xy, axis=(1, 2))) * np.mean(x2_sq))
    jordan_defect = num_j / den_j if (L > 1e-12 and den_j > 1e-24) else 0.0

    # Also measure power-associativity defect: [x, x, x^2] = (x^2)*(x^2) - x*(x*(x^2))
    X3 = np.einsum("kij,kj->ki", Mx, X2)
    X4_a = np.einsum("kij,kj->ki", Mx2, X2)
    X4_b = np.einsum("kij,kj->ki", Mx, X3)
    pa_num = float(np.mean(np.sum((X4_a - X4_b) ** 2, axis=1)))
    pa_den = float(np.mean(x2_sq ** 2))
    pa_defect = pa_num / pa_den if pa_den > 1e-24 else 0.0

    # Normalized non-associativity on full A (not just symmetrized T)
    PA = np.tensordot(A / np.sqrt(norm_A_sq), A / np.sqrt(norm_A_sq), axes=([2], [1]))
    RA = PA - PA.transpose(2, 1, 0, 3)
    L_full_A = 0.5 * float(np.sum(RA * RA))

    return {
        "m": m,
        "degenerate": False,
        "sym_frac": sym_frac,
        "h2": h2,
        "scalar_curv": s,
        "L": L,
        "L_full_A": L_full_A,
        "L_over_floor": L * m * (m - 1.0),
        "f_weyl": f_weyl,
        "f_ric": f_ric,
        "f_scalar": f_scalar,
        "eff_rank_G": eff_rank,
        "G_eig_min": float(G_eigs[0]),
        "G_eig_max": float(G_eigs[-1]),
        "jordan_defect": jordan_defect,
        "pa_defect": pa_defect,
    }


def make_odeco(m: int) -> np.ndarray:
    T = np.zeros((m, m, m))
    idx = np.arange(m)
    T[idx, idx, idx] = 1.0 / np.sqrt(m)
    return T


def make_regular_simplex(m: int) -> np.ndarray:
    s = np.sqrt(m + 1.0)
    w = np.full(m + 1, -1.0)
    w[0] = s - 1.0
    H = np.eye(m + 1) - np.outer(w, w) / (s * (s - 1.0))
    V = np.sqrt((m + 1.0) / m) * H[1:, :].T
    T = np.einsum("ra,rb,rc->abc", V, V, V)
    return T / np.linalg.norm(T)


def make_lorentzian(m: int) -> np.ndarray:
    T = np.zeros((m, m, m))
    T[0, 0, 0] = 2.0
    idx = np.arange(1, m)
    T[0, idx, idx] = T[idx, 0, idx] = T[idx, idx, 0] = 1.0
    return T / np.linalg.norm(T)


def make_jordan_sym(n: int, traceless: bool = False) -> np.ndarray:
    basis = []
    if not traceless:
        basis.append(np.eye(n) / np.sqrt(n))
    for i in range(n):
        for j in range(i + 1, n):
            M = np.zeros((n, n))
            M[i, j] = M[j, i] = 1.0 / np.sqrt(2.0)
            basis.append(M)
    for k in range(1, n):
        M = np.zeros((n, n))
        for i in range(k):
            M[i, i] = 1.0
        M[k, k] = -float(k)
        M /= np.linalg.norm(M)
        basis.append(M)
    B = np.array(basis)
    AB = 0.5 * (np.einsum("aij,bjk->abik", B, B) + np.einsum("bij,ajk->abik", B, B))
    T = np.einsum("abik,cki->abc", AB, B)
    return T / np.linalg.norm(T)


def make_jordan_herm(n: int, traceless: bool = False) -> np.ndarray:
    basis = []
    if not traceless:
        basis.append(np.eye(n, dtype=complex) / np.sqrt(n))
    for i in range(n):
        for j in range(i + 1, n):
            M1 = np.zeros((n, n), dtype=complex)
            M1[i, j] = M1[j, i] = 1.0 / np.sqrt(2.0)
            M2 = np.zeros((n, n), dtype=complex)
            M2[i, j] = -1j / np.sqrt(2.0)
            M2[j, i] = 1j / np.sqrt(2.0)
            basis.extend([M1, M2])
    for k in range(1, n):
        M = np.zeros((n, n), dtype=complex)
        for i in range(k):
            M[i, i] = 1.0
        M[k, k] = -float(k)
        M /= np.linalg.norm(M)
        basis.append(M)
    B = np.array(basis)
    AB = 0.5 * (np.einsum("aij,bjk->abik", B, B) + np.einsum("bij,ajk->abik", B, B))
    T = np.real(np.einsum("abik,cki->abc", AB, B))
    return T / np.linalg.norm(T)


def gaussian_null_stats(m: int, n_draws: int = 24, seed: int = 100) -> dict:
    rng = np.random.default_rng(seed)
    rows = [analyze_tensor(symmetrize3(rng.standard_normal((m, m, m))), seed=seed + i) for i in range(n_draws)]
    keys = ["sym_frac", "h2", "L", "L_over_floor", "f_weyl", "f_ric", "f_scalar", "eff_rank_G", "jordan_defect", "pa_defect"]
    out = {"m": m}
    for k in keys:
        vals = [r[k] for r in rows]
        out[k] = float(np.mean(vals))
        out[k + "_std"] = float(np.std(vals))
    return out


def random_bilinear_init_stats(m: int, h: int, n_draws: int = 20, seed: int = 200) -> dict:
    """Null baseline for an *untrained* unconstrained bilinear layer D((Wx)*(Vx))."""
    rng = np.random.default_rng(seed)
    rows = []
    for i in range(n_draws):
        W = rng.standard_normal((h, m)) / np.sqrt(m)
        V = rng.standard_normal((h, m)) / np.sqrt(m)
        D = rng.standard_normal((m, h)) / np.sqrt(h)
        A, _ = bilinear_layer_tensor(W, V, D)
        rows.append(analyze_tensor(A, seed=seed + i))
    keys = ["sym_frac", "h2", "L", "L_over_floor", "f_weyl", "f_ric", "f_scalar", "eff_rank_G", "jordan_defect", "pa_defect"]
    return {"m": m, **{k: float(np.mean([r[k] for r in rows])) for k in keys}}
