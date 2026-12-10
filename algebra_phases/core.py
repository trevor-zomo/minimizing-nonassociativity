"""Core operators, matrix-free Riemannian sphere Hessian, and algebra constructors
for the two-parameter quadratic curvature energy on S(Sym^3(R^m)):

    L_{alpha, gamma}(T) = 1/2 ||W||_F^2 + alpha ||Ric_0||_F^2 + gamma (||h||^2 - ||T||_F^2)^2

Standard squared commutator energy L(T) = sum_{a<b} ||[M_a, M_b]||_F^2 sits at
alpha_std = 2 / (m - 2) and gamma_std = 1 / (m * (m - 1)).
The undeformed Jordan-critical energy L_*(T) lifts only gamma to 1.5 * gamma_std.
"""

from __future__ import annotations

import math
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from scipy.sparse.linalg import LinearOperator, eigsh

DATA_DIR = Path(__file__).resolve().parent.parent / "data"

_PACK_CACHE: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]] = {}


def get_sym3_index(m: int):
    if m not in _PACK_CACHE:
        ii, jj, kk, ww = [], [], [], []
        for i in range(m):
            for j in range(i, m):
                for k in range(j, m):
                    ii.append(i)
                    jj.append(j)
                    kk.append(k)
                    if i == j == k:
                        ww.append(1.0)
                    elif i == j or j == k:
                        ww.append(math.sqrt(3.0))
                    else:
                        ww.append(math.sqrt(6.0))
        _PACK_CACHE[m] = (
            np.asarray(ii, dtype=np.intp),
            np.asarray(jj, dtype=np.intp),
            np.asarray(kk, dtype=np.intp),
            np.asarray(ww, dtype=np.float64),
        )
    return _PACK_CACHE[m]


def sym3(X: np.ndarray) -> np.ndarray:
    return (
        X
        + X.transpose(0, 2, 1)
        + X.transpose(1, 0, 2)
        + X.transpose(1, 2, 0)
        + X.transpose(2, 0, 1)
        + X.transpose(2, 1, 0)
    ) / 6.0


def pack(T: np.ndarray) -> np.ndarray:
    i, j, k, w = get_sym3_index(T.shape[0])
    return T[i, j, k] * w


def unpack(v: np.ndarray, m: int) -> np.ndarray:
    i, j, k, w = get_sym3_index(m)
    vals = v / w
    T = np.zeros((m, m, m), dtype=np.float64)
    T[i, j, k] = vals
    T[i, k, j] = vals
    T[j, i, k] = vals
    T[j, k, i] = vals
    T[k, i, j] = vals
    T[k, j, i] = vals
    return T


def coeff_rs(m: int, alpha: float | None, gamma: float | None) -> tuple[float, float]:
    """Convert (alpha, gamma) on (||Ric_0||_F^2, S^2) into offsets (c_r, c_s) on (||Ric||_F^2, S^2).

    Passing None defaults that specific weight independently to its standard value
    alpha_std = 2 / (m - 2) or gamma_std = 1 / (m * (m - 1)).
    """
    if m < 3:
        raise ValueError(f"Weyl-Ricci-scalar weights (alpha, gamma) require m >= 3, got m={m}")
    a_std = 2.0 / (m - 2)
    g_std = 1.0 / (m * (m - 1))
    a_eff = a_std if alpha is None else float(alpha)
    g_eff = g_std if gamma is None else float(gamma)
    c_r = a_eff - a_std
    c_s = (g_eff - g_std) - c_r / m
    return c_r, c_s


def loss_and_grad(T: np.ndarray, alpha: float | None = None, gamma: float | None = None) -> tuple[float, np.ndarray]:
    m = T.shape[0]
    c_r, c_s = coeff_rs(m, alpha, gamma)
    T1 = T.reshape(m, m * m)
    T2 = T.reshape(m * m, m)
    I0 = float(np.sum(T * T))
    G = T1 @ T1.T
    I1 = float(np.sum(G * G))

    P = (T2 @ T2.T).reshape(m, m, m, m)
    Pt = P.transpose(0, 3, 2, 1).reshape(m * m, m * m)
    g2_half = (Pt @ T2).reshape(m, m, m)
    I2 = float(np.sum(T * g2_half))

    val = I1 - I2
    grad_raw = 4.0 * (G @ T1).reshape(m, m, m) - 4.0 * g2_half

    if c_r != 0.0 or c_s != 0.0:
        eye = np.eye(m)
        h = np.einsum("abb->a", T)
        H2 = float(np.dot(h, h))
        if c_r != 0.0:
            B = np.einsum("abc,c->ab", T, h)
            R = B - G
            val += c_r * float(np.sum(R * R))
            u = np.einsum("ab,abc->c", R, T)
            grad_raw += c_r * (
                2.0 * R[:, :, None] * h[None, None, :]
                + 2.0 * u[:, None, None] * eye[None, :, :]
                - 4.0 * (R @ T1).reshape(m, m, m)
            )
        if c_s != 0.0:
            s = H2 - I0
            val += c_s * s * s
            grad_raw += 4.0 * c_s * s * (h[:, None, None] * eye[None, :, :] - T)

    return val, sym3(grad_raw)


def riemannian_stats(T: np.ndarray, alpha: float | None = None, gamma: float | None = None) -> dict:
    m = T.shape[0]
    T = T / np.linalg.norm(T)
    val, g = loss_and_grad(T, alpha, gamma)
    g_r = g - 4.0 * val * T
    T1 = T.reshape(m, m * m)
    G = T1 @ T1.T
    h = np.einsum("abb->a", T)
    h2 = float(np.dot(h, h))
    B = np.einsum("abc,c->ab", T, h)
    R = B - G
    if m < 3:
        raise ValueError(f"riemannian_stats Weyl splitting requires m >= 3, got m={m}")
    ric0_sq = max(0.0, float(np.sum(R * R)) - (h2 - 1.0) ** 2 / m)
    f_scal_e = (h2 - 1.0) ** 2 / (m * (m - 1))
    f_ric_e = (2.0 / (m - 2)) * ric0_sq
    L0 = val if (alpha is None and gamma is None) else loss_and_grad(T)[0]
    f_weyl_e = max(0.0, L0 - f_ric_e - f_scal_e)
    denom = max(L0, 1e-30)

    rng = np.random.default_rng(7)
    num, den = 0.0, 0.0
    for _ in range(8):
        x = rng.standard_normal(m)
        x /= np.linalg.norm(x)
        Mx = np.tensordot(T, x, axes=([0], [0]))
        x2 = Mx @ x
        Mx2 = np.tensordot(T, x2, axes=([0], [0]))
        comm = Mx @ Mx2 - Mx2 @ Mx
        num += float(np.sum(comm * comm))
        den += float(np.sum((Mx @ Mx2) ** 2))
    return {
        "m": m,
        "L": float(val),
        "L0": float(L0),
        "grad_r": float(np.linalg.norm(g_r)),
        "h2": h2,
        "f_W": f_weyl_e / denom,
        "f_R": f_ric_e / denom,
        "f_s": f_scal_e / denom,
        "ric0_norm": math.sqrt(ric0_sq),
        "r_G": 1.0 / float(np.sum(G * G)),
        "J_def": math.sqrt(num / max(den, 1e-30)),
    }


class FastSphereHessian:
    """Matrix-free Riemannian Hessian of L_{alpha, gamma} on S(Sym^3(R^m)), projecting out
    the radial direction and the so(m) orbit tangent space without materializing a D x n_rot basis."""

    def __init__(
        self,
        T: np.ndarray,
        alpha: float | None = None,
        gamma: float | None = None,
        shift: float = 1.0,
        gram_tol: float = 1e-10,
    ):
        T = np.ascontiguousarray(sym3(T), dtype=np.float64)
        T = T / np.linalg.norm(T)
        self.T = T
        self.m = T.shape[0]
        m = self.m
        self.D = m * (m + 1) * (m + 2) // 6
        self.c_r, self.c_s = coeff_rs(m, alpha, gamma)
        self.shift = shift
        self.T1 = T.reshape(m, m * m)
        self.T2 = T.reshape(m * m, m)
        self.G = self.T1 @ self.T1.T
        P = (self.T2 @ self.T2.T).reshape(m, m, m, m)

        iu, ju = np.triu_indices(m, k=1)
        self.iu = iu
        self.ju = ju
        self.n_rot = len(iu)
        G = self.G
        M = 4.0 * (
            P[iu[:, None], ju[None, :], ju[:, None], iu[None, :]]
            - P[iu[:, None], iu[None, :], ju[:, None], ju[None, :]]
        )
        M += (iu[:, None] == iu[None, :]) * G[ju[:, None], ju[None, :]]
        M -= (iu[:, None] == ju[None, :]) * G[ju[:, None], iu[None, :]]
        M -= (ju[:, None] == iu[None, :]) * G[iu[:, None], ju[None, :]]
        M += (ju[:, None] == ju[None, :]) * G[iu[:, None], iu[None, :]]
        M *= 3.0
        M = 0.5 * (M + M.T)

        self.Pt = np.ascontiguousarray(P.transpose(0, 3, 2, 1).reshape(m * m, m * m))
        del P

        evals, evecs = np.linalg.eigh(M)
        del M
        tol = gram_tol * max(float(evals[-1]), 1.0)
        keep = evals > tol
        self.orb_evals_inv = 1.0 / evals[keep]
        self.orb_evecs = np.ascontiguousarray(evecs[:, keep])
        self.dim_orb = int(np.sum(keep))
        self.dim_aut = self.n_rot - self.dim_orb

        I1 = float(np.sum(G * G))
        g2_half = (self.Pt @ self.T2).reshape(m, m, m)
        I2 = float(np.sum(T * g2_half))
        self.val = I1 - I2
        grad_raw = 4.0 * (G @ self.T1).reshape(m, m, m) - 4.0 * g2_half
        self.eye = np.eye(m)
        self.h = np.einsum("abb->a", T)
        self.h2 = float(np.dot(self.h, self.h))
        self.B = np.einsum("abc,c->ab", T, self.h)
        self.R = self.B - G
        if self.c_r != 0.0:
            self.val += self.c_r * float(np.sum(self.R * self.R))
            u = np.einsum("ab,abc->c", self.R, T)
            grad_raw += self.c_r * (
                2.0 * self.R[:, :, None] * self.h[None, None, :]
                + 2.0 * u[:, None, None] * self.eye[None, :, :]
                - 4.0 * (self.R @ self.T1).reshape(m, m, m)
            )
        if self.c_s != 0.0:
            s = self.h2 - 1.0
            self.val += self.c_s * s * s
            grad_raw += 4.0 * self.c_s * s * (self.h[:, None, None] * self.eye[None, :, :] - T)
        g = sym3(grad_raw)
        self.grad_r = float(np.linalg.norm(g - 4.0 * self.val * T))

    def apply_J(self, a_vec: np.ndarray) -> np.ndarray:
        m = self.m
        A = np.zeros((m, m), dtype=np.float64)
        A[self.iu, self.ju] = a_vec
        A[self.ju, self.iu] = -a_vec
        X = (A @ self.T1).reshape(m, m, m)
        return X + X.transpose(1, 0, 2) + X.transpose(2, 1, 0)

    def apply_Jt(self, V: np.ndarray) -> np.ndarray:
        W = V.reshape(self.m, self.m * self.m) @ self.T1.T
        return 3.0 * (W[self.iu, self.ju] - W[self.ju, self.iu])

    def project_tangent_tensor(self, V: np.ndarray) -> tuple[np.ndarray, float, np.ndarray]:
        rad = float(np.sum(self.T * V))
        rhs = self.apply_Jt(V)
        a_vec = self.orb_evecs @ (self.orb_evals_inv * (self.orb_evecs.T @ rhs))
        orb_T = self.apply_J(a_vec)
        return V - rad * self.T - orb_T, rad, orb_T

    def raw_hvp_tensor(self, V: np.ndarray) -> np.ndarray:
        m = self.m
        V1 = V.reshape(m, m * m)
        V2 = V.reshape(m * m, m)
        dG = self.T1 @ V1.T
        dG = dG + dG.T
        out = 4.0 * (dG @ self.T1 + self.G @ V1).reshape(m, m, m)
        out -= 12.0 * (self.Pt @ V2).reshape(m, m, m)

        if self.c_r != 0.0 or self.c_s != 0.0:
            dh = np.einsum("cdd->c", V)
            if self.c_r != 0.0:
                dB = np.einsum("abc,c->ab", V, self.h) + np.einsum("abc,c->ab", self.T, dh)
                dR = dB - dG
                du = np.einsum("ab,abc->c", dR, self.T) + np.einsum("ab,abc->c", self.R, V)
                out += self.c_r * (
                    2.0 * (dR[:, :, None] * self.h[None, None, :] + self.R[:, :, None] * dh[None, None, :])
                    + 2.0 * du[:, None, None] * self.eye[None, :, :]
                    - 4.0 * (dR @ self.T1 + self.R @ V1).reshape(m, m, m)
                )
            if self.c_s != 0.0:
                s = self.h2 - 1.0
                ds = 2.0 * float(np.dot(self.h, dh)) - 2.0 * float(np.sum(self.T * V))
                out += 4.0 * ds * self.c_s * (self.h[:, None, None] * self.eye[None, :, :] - self.T)
                out += 4.0 * s * self.c_s * (dh[:, None, None] * self.eye[None, :, :] - V)

        return sym3(out) - 4.0 * self.val * V

    def smallest_normal_eigs(
        self,
        k: int = 8,
        tol: float = 1e-6,
        maxiter: int = 600,
        ncv: int | None = None,
        return_vecs: bool = False,
        seed: int = 123,
    ):
        n_norm = self.D - 1 - self.dim_orb
        if n_norm <= 0:
            return (np.array([]), np.zeros((self.D, 0))) if return_vecs else np.array([])
        k_use = min(k, max(1, n_norm - 1))

        # Shift spectrum away from zero so ARPACK's relative residual check |r| <= tol * |lambda|
        # does not stall at marginal critical points (lambda_min = 0).
        eig_bias = 0.5
        def mv(v: np.ndarray) -> np.ndarray:
            Vp, rad, orb_T = self.project_tangent_tensor(unpack(v, self.m))
            hv_p, _, _ = self.project_tangent_tensor(self.raw_hvp_tensor(Vp))
            return pack(hv_p + eig_bias * Vp + (self.shift + eig_bias) * (rad * self.T + orb_T))

        if self.D <= 180:
            eye = np.eye(self.D)
            H = np.column_stack([mv(eye[:, i]) for i in range(self.D)])
            evals, evecs = np.linalg.eigh(0.5 * (H + H.T))
            evals = evals - eig_bias
            m_ret = min(k, n_norm)
            vals, vecs = evals[:m_ret], evecs[:, :m_ret]
            assert float(vals[-1]) < self.shift - 1e-6, (
                f"Dense eigensolve hit orbit shift ({vals[-1]:.4f} >= {self.shift:.4f}); pass a larger shift"
            )
            for col in range(vecs.shape[1]):
                _, rad, orb_T = self.project_tangent_tensor(unpack(vecs[:, col], self.m))
                leak = float(np.sqrt(rad * rad + np.sum(orb_T * orb_T)))
                assert leak < 1e-5, f"Orbit leakage detected: {leak:.2e}"
            return (vals, vecs) if return_vecs else vals

        op = LinearOperator((self.D, self.D), matvec=mv, dtype=np.float64)
        rng = np.random.default_rng(seed)
        V0p, _, _ = self.project_tangent_tensor(unpack(rng.standard_normal(self.D), self.m))
        v0 = pack(V0p)
        v0 /= np.linalg.norm(v0)
        ncv_use = min(self.D, max(28, 3 * k_use + 8)) if ncv is None else min(self.D, ncv)
        vals, vecs = eigsh(op, k=k_use, which="SA", v0=v0, tol=tol, maxiter=maxiter, ncv=ncv_use)
        vals = vals - eig_bias
        order = np.argsort(vals)
        vals, vecs = vals[order], vecs[:, order]
        for col in range(vecs.shape[1]):
            _, rad, orb_T = self.project_tangent_tensor(unpack(vecs[:, col], self.m))
            leak = float(np.sqrt(rad * rad + np.sum(orb_T * orb_T)))
            assert leak < 1e-5, f"Orbit leakage detected: {leak:.2e}"
        return (vals, vecs) if return_vecs else vals


# ---------------------------------------------------------------------------
# Algebra constructors (canonical trace inner product: primitive idempotents have norm 1)
# ---------------------------------------------------------------------------

def norm2_jordan(n: int, beta: int) -> float:
    m = n + beta * n * (n - 1) // 2
    lam_g = 1.0 + beta * (n - 2) / 4.0
    return m / n + (m - 1) * lam_g


def make_spin(m: int) -> np.ndarray:
    """Spin factor R*e (+) R^{m-1} (rank n = 2, beta = m - 2)."""
    T = np.zeros((m, m, m), dtype=np.float64)
    s = 1.0 / math.sqrt(2.0)
    T[0, 0, 0] = s
    for a in range(1, m):
        T[0, a, a] = T[a, 0, a] = T[a, a, 0] = s
    return T


def make_sym_jordan(n: int) -> np.ndarray:
    """Real symmetric Jordan algebra Sym(n, R), m = n(n+1)/2."""
    mats = []
    for i in range(n):
        E = np.zeros((n, n))
        E[i, i] = 1.0
        mats.append(E)
    s2 = 1.0 / math.sqrt(2.0)
    for i in range(n):
        for j in range(i + 1, n):
            E = np.zeros((n, n))
            E[i, j] = E[j, i] = s2
            mats.append(E)
    M = np.stack(mats, axis=0)
    return sym3(np.einsum("aij,bjk,cki->abc", M, M, M, optimize=True))


def make_herm_c(n: int) -> np.ndarray:
    """Complex Hermitian Jordan algebra Herm(n, C), m = n^2."""
    mats = []
    for i in range(n):
        E = np.zeros((n, n), dtype=np.complex128)
        E[i, i] = 1.0
        mats.append(E)
    s2 = 1.0 / math.sqrt(2.0)
    for i in range(n):
        for j in range(i + 1, n):
            E1 = np.zeros((n, n), dtype=np.complex128)
            E1[i, j] = E1[j, i] = s2
            mats.append(E1)
            E2 = np.zeros((n, n), dtype=np.complex128)
            E2[i, j] = 1j * s2
            E2[j, i] = -1j * s2
            mats.append(E2)
    M = np.stack(mats, axis=0)
    return sym3(np.real(np.einsum("aij,bjk,cki->abc", M, M, M, optimize=True)))


def make_herm_h(n: int) -> np.ndarray:
    """Quaternionic Hermitian Jordan algebra Herm(n, H), m = n(2n-1)."""
    s0 = np.array([[1, 0], [0, 1]], dtype=np.complex128)
    s1 = np.array([[0, 1j], [1j, 0]], dtype=np.complex128)
    s2 = np.array([[0, 1], [-1, 0]], dtype=np.complex128)
    s3 = np.array([[1j, 0], [0, -1j]], dtype=np.complex128)
    mats = []
    for i in range(n):
        E = np.zeros((2 * n, 2 * n), dtype=np.complex128)
        E[2 * i : 2 * i + 2, 2 * i : 2 * i + 2] = s0
        mats.append(E)
    c = 1.0 / math.sqrt(2.0)
    for i in range(n):
        for j in range(i + 1, n):
            for q in (s0, s1, s2, s3):
                E = np.zeros((2 * n, 2 * n), dtype=np.complex128)
                E[2 * i : 2 * i + 2, 2 * j : 2 * j + 2] = c * q
                E[2 * j : 2 * j + 2, 2 * i : 2 * i + 2] = c * q.conj().T
                mats.append(E)
    M = np.stack(mats, axis=0)
    return sym3(0.5 * np.real(np.einsum("aij,bjk,cki->abc", M, M, M, optimize=True)))


def make_albert_j3_oct() -> np.ndarray:
    """Exceptional Euclidean Jordan (Albert) algebra J_3(O), m = 27."""
    triples = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]
    mult = np.zeros((8, 8, 8))
    for i in range(8):
        mult[0, i, i] = mult[i, 0, i] = 1.0
    for i in range(1, 8):
        mult[i, i, 0] = -1.0
    for a, b, c in triples:
        for x, y, z in [(a, b, c), (b, c, a), (c, a, b)]:
            mult[x, y, z] = 1.0
        for x, y, z in [(b, a, c), (c, b, a), (a, c, b)]:
            mult[x, y, z] = -1.0

    def oconj(x: np.ndarray) -> np.ndarray:
        c = -x.copy()
        c[0] = x[0]
        return c

    T = np.zeros((27, 27, 27))
    for i in range(3):
        T[i, i, i] = 1.0
    for slot in range(3):
        i1, i2 = (slot + 1) % 3, (slot + 2) % 3
        off = 3 + 8 * slot
        for k in range(8):
            idx = off + k
            for d in (i1, i2):
                T[d, idx, idx] = T[idx, d, idx] = T[idx, idx, d] = 0.5
    val_scale = 1.0 / (2.0 * math.sqrt(2.0))
    for i in range(8):
        ei = np.zeros(8)
        ei[i] = 1.0
        for j in range(8):
            ej = np.zeros(8)
            ej[j] = 1.0
            prod = oconj(np.einsum("ijk,i,j->k", mult, ei, ej))
            for k in range(8):
                if prod[k] != 0.0:
                    v = val_scale * prod[k]
                    a, b, c = 3 + i, 11 + j, 19 + k
                    T[a, b, c] = T[a, c, b] = T[b, a, c] = T[b, c, a] = T[c, a, b] = T[c, b, a] = v
    return T


def make_matsuo_sn(n: int, eta: float) -> np.ndarray:
    """Unit-normalized Matsuo algebra M_eta(S_n) in dim m = n(n-1)/2 (-1/(n-2) < eta < 1)."""
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(edges)
    G = np.eye(m)
    C = np.zeros((m, m, m))
    for a in range(m):
        sa = set(edges[a])
        C[a, a, a] = 1.0
        for b in range(a + 1, m):
            sb = set(edges[b])
            if len(sa & sb) == 1:
                v = 0.5 * eta
                G[a, b] = G[b, a] = v
                C[a, a, b] = C[a, b, a] = C[b, a, a] = v
                C[b, b, a] = C[b, a, b] = C[a, b, b] = v
    ev, ec = np.linalg.eigh(G)
    assert ev[0] > 1e-10, f"Matsuo form not PD at n={n}, eta={eta}: min eig={ev[0]}"
    G_mhalf = ec @ (ec.T / np.sqrt(ev)[:, None])
    for a in range(m):
        sa = set(edges[a])
        for b in range(a + 1, m):
            sb = set(edges[b])
            if len(sa & sb) != 1:
                continue
            for c in range(b + 1, m):
                sc = set(edges[c])
                u = sa | sb | sc
                if len(u) == 3:
                    v = 0.5 * eta * (eta - 1.0)
                elif len(u) == 4 and len(sa & sb & sc) == 1:
                    v = 0.5 * eta * eta
                else:
                    continue
                C[a, b, c] = C[a, c, b] = C[b, a, c] = C[b, c, a] = C[c, a, b] = C[c, b, a] = v
    T = sym3(np.einsum("ai,bj,ck,ijk->abc", G_mhalf, G_mhalf, G_mhalf, C, optimize=True))
    return T / np.linalg.norm(T)


def hollow_zero_sum_basis(n: int) -> list[np.ndarray]:
    """Four S_n-invariant basis cubics on Triang T(n) = R*1 (+) [n-2, 2], m = (n-1)(n-2)/2."""
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    ne = len(edges)
    C = np.zeros((n, ne))
    for k, (i, j) in enumerate(edges):
        C[i, k] = C[j, k] = 1.0
    _, s, Vt = np.linalg.svd(C, full_matrices=True)
    Q = Vt[int(np.sum(s > 1e-10)) :].T
    d = Q.shape[1]
    assert d == n * (n - 3) // 2
    mats = np.zeros((d, n, n))
    s2 = 1.0 / math.sqrt(2.0)
    for k, (i, j) in enumerate(edges):
        mats[:, i, j] = mats[:, j, i] = Q[k] * s2
    m = 1 + d
    T_mat = np.zeros((m, m, m))
    T_mat[1:, 1:, 1:] = np.einsum("aij,bjk,cki->abc", mats, mats, mats, optimize=True)
    T_mat = sym3(T_mat)
    T_mat /= np.linalg.norm(T_mat)

    E_vals = Q * s2
    T_sch = np.zeros((m, m, m))
    T_sch[1:, 1:, 1:] = 2.0 * np.einsum("ea,eb,ec->abc", E_vals, E_vals, E_vals, optimize=True)
    T_sch = sym3(T_sch)
    T_sch /= np.linalg.norm(T_sch)

    T_id3 = np.zeros((m, m, m))
    T_id3[0, 0, 0] = 1.0
    T_cr = np.zeros((m, m, m))
    for a in range(1, m):
        T_cr[0, a, a] = T_cr[a, 0, a] = T_cr[a, a, 0] = 1.0
    return [T_mat, T_sch, T_cr, T_id3]


def find_triang_upper(n: int, gamma_mult: float = 1.0) -> tuple[np.ndarray, float, float]:
    """Locate the upper compressed-Jordan critical point in the 4D S_n-invariant space of T(n)."""
    basis = hollow_zero_sum_basis(n)
    T_mat, T_sch, T_cr, T_id3 = basis
    m = T_mat.shape[0]
    gamma = gamma_mult / (m * (m - 1))
    B_mat = np.column_stack([pack(t) for t in basis])
    U, s, _ = np.linalg.svd(B_mat, full_matrices=False)
    B_orth = U[:, s > 1e-11]
    B_arr = np.stack([unpack(B_orth[:, i], m) for i in range(B_orth.shape[1])], axis=0)

    def fj(c: np.ndarray):
        cn = float(np.linalg.norm(c))
        u = c / cn
        val, g = loss_and_grad(np.tensordot(u, B_arr, axes=([0], [0])), gamma=gamma)
        gu = np.tensordot(B_arr, g, axes=([1, 2, 3], [0, 1, 2]))
        return val, (gu - 4.0 * val * u) / cn

    seed_T = 0.85 * T_mat + 0.48 * (T_cr / np.linalg.norm(T_cr)) + 0.20 * T_id3
    # At n = 7, seed slightly closer to the pure matrix branch to avoid the lower Schur branch.
    if n == 7:
        seed_T = 0.90 * T_mat - 0.18 * T_sch + 0.42 * (T_cr / np.linalg.norm(T_cr)) + 0.12 * T_id3
    c0 = B_orth.T @ pack(seed_T)
    c0 /= np.linalg.norm(c0)
    res = minimize(fj, c0, jac=True, method="BFGS", options={"gtol": 1e-12, "maxiter": 250})
    u = res.x / np.linalg.norm(res.x)
    Tc = np.tensordot(u, B_arr, axes=([0], [0]))
    ov = float(np.sum(T_mat * T_sch))
    coef = np.linalg.solve([[1.0, ov], [ov, 1.0]], [float(np.sum(Tc * T_mat)), float(np.sum(Tc * T_sch))])
    return Tc, gamma, float(coef[1] / coef[0])


def self_test() -> None:
    rng = np.random.default_rng(0)
    m = 7
    T = sym3(rng.standard_normal((m, m, m)))
    T /= np.linalg.norm(T)
    V = sym3(rng.standard_normal((m, m, m)))
    V -= float(np.sum(T * V)) * T
    V /= np.linalg.norm(V)
    # Verify coeff_rs defaults gamma independently of alpha
    assert coeff_rs(m, 0.5 * 2.0 / (m - 2), None) == coeff_rs(m, 0.5 * 2.0 / (m - 2), 1.0 / (m * (m - 1)))
    alpha, gamma = 0.41, 0.87
    f0, g0 = loss_and_grad(T, alpha, gamma)
    eps = 1e-6
    fp, gp = loss_and_grad(T + eps * V, alpha, gamma)
    fm, gm = loss_and_grad(T - eps * V, alpha, gamma)
    err_g = abs((fp - fm) / (2 * eps) - float(np.sum(g0 * V)))
    fsh = FastSphereHessian(T, alpha, gamma)
    err_h = float(np.linalg.norm(fsh.raw_hvp_tensor(V) - ((gp - gm) / (2 * eps) - 4.0 * f0 * V)))
    a = rng.standard_normal(fsh.n_rot)
    err_adj = abs(float(np.sum(fsh.apply_J(a) * V) - np.dot(a, fsh.apply_Jt(V))))
    Vp, _, _ = fsh.project_tangent_tensor(V)
    err_p = float(np.linalg.norm(fsh.apply_Jt(Vp)))
    # Verify Weyl-Ricci-scalar energy decomposition matches loss_and_grad
    st = riemannian_stats(T)
    err_decomp = abs((st["f_W"] + st["f_R"] + st["f_s"]) - 1.0)
    assert max(err_g, err_h, err_adj, err_p, err_decomp) < 1e-8, (err_g, err_h, err_adj, err_p, err_decomp)
    print(f"[OK] core self-test: err_g={err_g:.1e} err_h={err_h:.1e} err_adj={err_adj:.1e} err_p={err_p:.1e}")


if __name__ == "__main__":
    self_test()
