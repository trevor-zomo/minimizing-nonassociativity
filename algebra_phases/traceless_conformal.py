"""Conformal Weyl shift invariance, traceless Jordan minima J_n(F_beta)_0^def (R, C, H),
low-alpha conformal lifts (starting at m = 44), and step-controlled 5D cusp closure.

Saves all tables and trajectories to data/traceless_conformal_results.json.
"""

from __future__ import annotations

import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

from algebra_phases.core import (
    FastSphereHessian,
    loss_and_grad,
    make_herm_c,
    make_herm_h,
    make_sym_jordan,
    pack,
    riemannian_stats,
    sym3,
    unpack,
)

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"


def scales_of(d: float, beta: float) -> tuple[float, np.ndarray]:
    dv = beta * d
    ds = 0.5 * (d - 1.0) * (beta * d + 2.0)
    nc = 0.25 * beta * ds
    nd = ds * (beta * d * d + (4.0 - 2.0 * beta) * d - 8.0) / (4.0 * d)
    return 1.0 + dv + ds, np.sqrt(np.array([1.0, 3.0 * dv, 3.0 * ds, 3.0 * nc, nd]))


def red_energy_5d(w: np.ndarray, d: float, beta: int, alpha_mult: float, gm: float):
    """Exact 5-variable reduced L_{alpha, gamma}(T / ||T||_F) on Aut(J_d(F_beta))-invariant
    tensors in Sym^3(J_{d+1}(F_beta)_0) = Sym^3(R + F_beta^d + J_d(F_beta)_0) for beta in {1, 2}.
    Compatible with complex-step differentiation.
    """
    x, y, z, p, q = w
    dv = beta * d
    ds = 0.5 * (d - 1.0) * (beta * d + 2.0)
    nc = 0.25 * beta * ds
    nd = ds * (beta * d * d + (4.0 - 2.0 * beta) * d - 8.0) / (4.0 * d)
    md = d + 0.5 * beta * d * (d - 1.0)
    lam_g = 1.0 + 0.25 * beta * (d - 2.0)
    k4_dddd = (md / d) ** 2 + ds * lam_g * (lam_g - 0.125 * beta * d) - (1.0 + 7.0 * ds) / (d * d) - (6.0 / d) * nd
    if beta == 1:
        k4_cccc = (d - 1.0) * (d - 2.0) * (d + 2.0) / (64.0 * d)
        k4_cccd = (d - 1.0) * (d - 2.0) * (d + 2.0) * (d + 4.0) / (64.0 * d)
    elif beta == 2:
        k4_cccc = -8.0 * (d - 1.0) * (d + 1.0) / (64.0 * d)
        k4_cccd = 8.0 * (d - 1.0) * (d + 1.0) * (d - 2.0) * (d + 2.0) / (64.0 * d)
    else:
        raise ValueError(f"Unsupported beta={beta}")

    m = 1.0 + dv + ds
    gv = nc / dv
    gs_c = nc / ds
    gs_d = nd / ds
    I0 = x * x + 3.0 * dv * y * y + 3.0 * ds * z * z + 3.0 * nc * p * p + nd * q * q
    h0 = x + dv * y + ds * z
    G0 = x * x + dv * y * y + ds * z * z
    Gv = 2.0 * y * y + 2.0 * gv * p * p
    Gs = 2.0 * z * z + gs_c * p * p + gs_d * q * q
    I1 = G0 * G0 + dv * Gv * Gv + ds * Gs * Gs
    I2 = (
        x ** 4
        + 4.0 * x * (dv * y ** 3 + ds * z ** 3)
        + 3.0 * (dv * y ** 4 + ds * z ** 4)
        + 6.0 * (y * y * p * p * nc + z * z * q * q * nd)
        + 12.0 * (y * z * p * p * nc)
        + 3.0 * (p ** 4) * k4_cccc
        + 4.0 * (p ** 3) * q * k4_cccd
        + (q ** 4) * k4_dddd
    )
    L_std = I1 - I2
    R0 = h0 * x - G0
    Rv = h0 * y - Gv
    Rs = h0 * z - Gs
    s = R0 + dv * Rv + ds * Rs
    sa = s / m
    ric0_sq = (R0 - sa) ** 2 + dv * (Rv - sa) ** 2 + ds * (Rs - sa) ** 2
    alpha_std = 2.0 / (m - 2.0)
    gamma_std = 1.0 / (m * (m - 1.0))
    val = L_std + (alpha_mult - 1.0) * alpha_std * ric0_sq + (gm - 1.0) * gamma_std * s * s
    w_half = (L_std - alpha_std * ric0_sq - gamma_std * s * s) / (I0 * I0)
    return val / (I0 * I0), w_half, ric0_sq / (I0 * I0), (h0 * h0) / I0, (R0 / I0, Rv / I0, Rs / I0)


def init_left_u(n: int, beta: int, gm: float) -> np.ndarray:
    """Exact alpha = 0 minimum sqrt(u_*) T_0 - sqrt(1 - u_*) (w_hat * I) for split (n - 1, 1)."""
    d = float(n - 1)
    m, sc = scales_of(d, float(beta))
    u_t0 = np.array([(d - 1.0) / np.sqrt(n * d), (d - 1.0) / (2.0 * np.sqrt(n * d)), -1.0 / np.sqrt(n * d), 1.0, 1.0]) * sc
    u_t0 /= np.linalg.norm(u_t0)
    u_wi = np.array([1.0, 1.0 / 3.0, 1.0 / 3.0, 0.0, 0.0]) * sc
    u_wi /= np.linalg.norm(u_wi)
    w0 = float(red_energy_5d(u_t0 / sc, d, beta, 0.0, 0.0)[0])
    gval = gm / (m * (m - 1.0))
    k = (m + 2.0) / 3.0
    u0 = (m - 1.0) / (m + 2.0)
    u_star = (gval * k * k / (w0 + gval * k * k)) * u0
    return np.sqrt(u_star) * u_t0 - np.sqrt(1.0 - u_star) * u_wi


def newton_5d(d: float, beta: int, am: float, gm: float, u_init: np.ndarray, *, damped: bool = False, maxit: int = 40):
    """Complex-step Newton solver on S^4 for red_energy_5d."""
    _, sc = scales_of(d, float(beta))
    cur = u_init / np.linalg.norm(u_init)
    h_cs = 1e-50
    ev = np.zeros(4)
    f0 = 0.0
    gn = 0.0
    max_step = 0.08 if damped else 0.04
    for _ in range(maxit):
        _, _, Vt = np.linalg.svd(cur[None, :])
        E = Vt[1:].T

        def fc(t):
            u = np.sqrt(1.0 - np.sum(t * t)) * cur + E @ t
            return red_energy_5d(u / sc, d, beta, am, gm)[0]

        def gc(t):
            g = np.empty(4)
            for j in range(4):
                tc = t.astype(np.complex128)
                tc[j] += 1j * h_cs
                g[j] = fc(tc).imag / h_cs
            return g

        z = np.zeros(4)
        g0 = gc(z)
        gn = float(np.linalg.norm(g0))
        f0 = float(fc(z))
        H = np.empty((4, 4))
        eps = 1e-7
        for j in range(4):
            dz = np.zeros(4)
            dz[j] = eps
            H[:, j] = (gc(dz) - gc(-dz)) / (2.0 * eps)
        H = 0.5 * (H + H.T)
        ev = np.linalg.eigvalsh(H)
        scale_g = max(f0, 1e-12) * max(1.0, am)
        if gn < 1e-12 * scale_g:
            return bool(ev[0] > 0.0), cur, ev, f0, gn
        if not damped and ev[0] <= 0.0:
            return False, cur, ev, f0, gn
        sh = 0.0 if ev[0] > 1e-12 else (abs(ev[0]) + 1e-8)
        step = -np.linalg.solve(H + sh * np.eye(4), g0)
        nrm = float(np.linalg.norm(step))
        if nrm > max_step:
            step *= max_step / nrm
        cur = np.sqrt(1.0 - float(np.dot(step, step))) * cur + E @ step
        cur /= np.linalg.norm(cur)
        if not damped and nrm < 1e-13:
            return bool(ev[0] > 0.0), cur, ev, f0, gn
    return False, cur, ev, f0, gn


def build_traceless_split_basis(n: int, beta: int) -> tuple[int, np.ndarray, np.ndarray, np.ndarray]:
    """Build orthonormal 5-vector basis B of Aut(J_{n-1}(F_beta))-invariant subspace of Sym^3(J_n(F_beta)_0)."""
    d = n - 1
    if beta == 1:
        Tj = make_sym_jordan(n)
    elif beta == 2:
        Tj = make_herm_c(n)
    elif beta == 4:
        Tj = make_herm_h(n)
    else:
        raise ValueError(beta)
    m_full = Tj.shape[0]
    m = m_full - 1
    Q = np.zeros((m_full, m))
    Q[0, 0] = d / np.sqrt(n * d)
    Q[1:n, 0] = -1.0 / np.sqrt(n * d)
    for k in range(d - 1):
        Q[1:1 + k + 1, 1 + k] = 1.0
        Q[1 + k + 1, 1 + k] = -(k + 1)
        Q[:, 1 + k] /= np.linalg.norm(Q[:, 1 + k])
    dv = beta * d
    cv, cs, idx = d, d + dv, n
    for i in range(n):
        for j in range(i + 1, n):
            for _ in range(beta):
                if i == 0:
                    Q[idx, cv] = 1.0
                    cv += 1
                else:
                    Q[idx, cs] = 1.0
                    cs += 1
                idx += 1
    assert idx == m_full and cv == d + dv and cs == m
    T0 = np.einsum("ia,jb,kc,ijk->abc", Q, Q, Q, Tj, optimize=True)
    del Tj
    vi = np.arange(d, d + dv)
    si = np.concatenate([np.arange(1, d), np.arange(d + dv, m)])

    def make_t(coef):
        x, y, z, p, q = coef
        T = np.zeros((m, m, m))
        T[0, 0, 0] = x
        T[0, vi, vi] = T[vi, 0, vi] = T[vi, vi, 0] = y
        T[0, si, si] = T[si, 0, si] = T[si, si, 0] = z
        T[np.ix_(vi, vi, si)] = p * T0[np.ix_(vi, vi, si)]
        T[np.ix_(vi, si, vi)] = p * T0[np.ix_(vi, si, vi)]
        T[np.ix_(si, vi, vi)] = p * T0[np.ix_(si, vi, vi)]
        T[np.ix_(si, si, si)] = q * T0[np.ix_(si, si, si)]
        return T

    raw = np.column_stack([pack(make_t(np.eye(5)[k])) for k in range(5)])
    nrms = np.linalg.norm(raw, axis=0)
    B = raw / nrms
    assert np.linalg.norm(B.T @ B - np.eye(5)) < 1e-12
    t0_vec = pack(T0 / np.linalg.norm(T0))
    return m, B, nrms, t0_vec


def self_test() -> dict:
    rng = np.random.default_rng(0)
    max_weyl_rel = 0.0
    for m in (4, 6, 10, 15):
        T = sym3(rng.standard_normal((m, m, m)))
        w = rng.standard_normal(m)
        Tw = T + sym3(np.einsum("a,bc->abc", w, np.eye(m)))
        w0, _ = loss_and_grad(T, 0.0, 0.0)
        w1, _ = loss_and_grad(Tw, 0.0, 0.0)
        rel = abs(w1 - w0) / abs(w0)
        assert rel < 1e-14, f"Conformal invariance failed at m={m}: rel={rel}"
        max_weyl_rel = max(max_weyl_rel, rel)

    # Verify exact R_0(T(w)) matrix identity and linear-in-T_0(w,w,w) norm law on Sym_0(9, R) (m = 44)
    m9, _, _, t0_vec = build_traceless_split_basis(9, 1)
    T0 = unpack(t0_vec, m9)
    c, s1 = 0.87, 0.09
    max_ric_err = 0.0
    for _ in range(4):
        w = rng.standard_normal(m9)
        w /= np.linalg.norm(w)
        Tw = c * T0 + 3.0 * s1 * sym3(np.einsum("a,bc->abc", w, np.eye(m9)))
        h = np.einsum("abb->a", Tw)
        R = np.einsum("a,abc->bc", h, Tw) - np.einsum("aip,bip->ab", Tw, Tw)
        R0 = R - (np.trace(R) / m9) * np.eye(m9)
        Mw = np.einsum("a,abc->bc", w, T0)
        R0_pred = (m9 - 2.0) * s1 * (c * Mw + s1 * (np.outer(w, w) - np.eye(m9) / m9))
        twww = float(np.einsum("abc,a,b,c->", T0, w, w, w))
        rhs = ((m9 - 2.0) * s1) ** 2 * (c * c / m9 + s1 * s1 * (1.0 - 1.0 / m9) + 2.0 * c * s1 * twww)
        err = max(float(np.linalg.norm(R0 - R0_pred)), abs(float(np.sum(R0 * R0)) - rhs))
        assert err < 1e-13, f"Ric_0 shift identity failed: err={err}"
        max_ric_err = max(max_ric_err, err)

    # Diagonal split ordering on Sym_0(9, R) at scalar-flat conformal lift u_0 = (m - 1)/(m + 2)
    Tj9 = make_sym_jordan(9)
    Q = np.zeros((45, 44))
    for k in range(8):
        Q[:k + 1, k] = 1.0
        Q[k + 1, k] = -(k + 1)
        Q[:, k] /= np.linalg.norm(Q[:, k])
    Q[9:, 8:] = np.eye(36)
    T0_diag = np.einsum("ia,jb,kc,ijk->abc", Q, Q, Q, Tj9, optimize=True)
    T0_diag /= np.linalg.norm(T0_diag)
    u0 = (m9 - 1.0) / (m9 + 2.0)
    split_ric0 = []
    for k in range(1, 9):
        diag = np.array([9.0 - k] * k + [-float(k)] * (9 - k))
        diag /= np.linalg.norm(diag)
        w = Q[:9, :].T @ diag
        Wi = sym3(np.einsum("a,bc->abc", w, np.eye(m9)))
        Wi /= np.linalg.norm(Wi)
        Tw = np.sqrt(u0) * T0_diag + np.sqrt(1.0 - u0) * Wi
        v1, _ = loss_and_grad(Tw, 1.0, 0.0)
        v0, _ = loss_and_grad(Tw, 0.0, 0.0)
        split_ric0.append({"split": [k, 9 - k], "ric0_sq": float(v1 - v0)})

    # Cross-check exact 5D reduced energy against full 3-tensor loss_and_grad at (beta=1, n=9, m=44) and (beta=2, n=7, m=48)
    max_red_rel = 0.0
    for beta, n in [(1, 9), (2, 7)]:
        m, B, nrms, _ = build_traceless_split_basis(n, beta)
        _, sc = scales_of(float(n - 1), float(beta))
        assert np.allclose(nrms, sc, rtol=1e-12, atol=1e-12)
        for am, gv in [(1.0, 1.0 / (m * (m - 1.0))), (0.01, 1.0), (0.37, 0.05)]:
            u = rng.standard_normal(5)
            u /= np.linalg.norm(u)
            T = unpack(B @ u, m)
            v_full, _ = loss_and_grad(T, am * 2.0 / (m - 2.0), gv)
            v_red = float(red_energy_5d(u / sc, float(n - 1), beta, am, gv * m * (m - 1.0))[0])
            rel = abs(v_full - v_red) / max(1e-12, abs(v_full))
            assert rel < 1e-12, f"5D mismatch beta={beta} n={n}: {v_full} vs {v_red} (rel={rel})"
            max_red_rel = max(max_red_rel, rel)

    print(f"[OK] Self-test: max_weyl_rel={max_weyl_rel:.2e}, max_ric_err={max_ric_err:.2e}, max_red_rel={max_red_rel:.2e}")
    return {
        "max_weyl_rel": max_weyl_rel,
        "max_ric_err": max_ric_err,
        "max_red_rel": max_red_rel,
        "sym0_9_splits": split_ric0,
    }


def solve_full_hessian_table() -> dict:
    """Full ambient FastSphereHessian spectra across R, C, H for standard L, L_*, low-alpha left lifts, and high-alpha."""
    std_rows = []
    lstar_rows = []
    left_rows = []
    high_alpha_rows = []
    kick_rows = {}

    cases = [
        ("Sym_0(9,R)", 1, 9),
        ("Sym_0(10,R)", 1, 10),
        ("Herm_0(6,C)", 2, 6),
        ("Herm_0(7,C)", 2, 7),
        ("Herm_0(8,C)", 2, 8),
        ("Herm_0(5,H)", 4, 5),
        ("Herm_0(6,H)", 4, 6),
    ]
    print("\n=== Full ambient FastSphereHessian table: J_n(F_beta)_0^def ===")
    for name, beta, n in cases:
        m, B, nrms, t0_vec = build_traceless_split_basis(n, beta)
        gstd = 1.0 / (m * (m - 1.0))
        yg = -np.sqrt(2.5 / (2.0 * n))
        c_guess = np.array([1.6 * yg, yg, yg, 1.0, 1.0]) * nrms
        c_guess /= np.linalg.norm(c_guess)

        def eval_point(alpha_mult: float, gm: float, c_init: np.ndarray, k_eigs: int = 6):
            alpha = alpha_mult * 2.0 / (m - 2.0)
            gval = gm * gstd
            if beta in (1, 2):
                ok, ch, _, f5, _ = newton_5d(float(n - 1), beta, alpha_mult, gm, c_init, damped=(alpha_mult >= 0.5))
                assert ok or alpha_mult >= 0.5
            else:
                def fg5(c):
                    r = float(np.linalg.norm(c))
                    cc = c / r
                    vv, gg = loss_and_grad(unpack(B @ cc, m), alpha, gval)
                    gc = B.T @ pack(gg)
                    return float(vv), (gc - float(np.dot(gc, cc)) * cc) / r

                res = minimize(fg5, c_init, method="BFGS", jac=True, options={"gtol": 1e-13, "maxiter": 400})
                ch = res.x / np.linalg.norm(res.x)
            T = unpack(B @ ch, m)
            st = riemannian_stats(T, alpha, gval)
            G_ev = np.linalg.eigvalsh(np.einsum("aip,bip->ab", T, T))
            fsh = FastSphereHessian(T, alpha, gval)
            ev = fsh.smallest_normal_eigs(k=k_eigs, maxiter=5000, ncv=36)
            wq = (ch / nrms) / (ch[4] / nrms[4])
            return T, ch, {
                "name": name,
                "beta": beta,
                "n": n,
                "m": m,
                "D": int(fsh.D),
                "alpha_mult": alpha_mult,
                "gm": gm,
                "E": float(st["L"]),
                "L_std": float(st["L0"]),
                "grad_r": float(st["grad_r"]),
                "h2": float(st["h2"]),
                "f_W": float(st["f_W"]),
                "f_R": float(st["f_R"]),
                "f_s": float(st["f_s"]),
                "r_G": float(st["r_G"]),
                "min_G_eig": float(G_ev[0]),
                "max_G_eig": float(G_ev[-1]),
                "J_def": float(st["J_def"]),
                "dim_orb": int(fsh.dim_orb),
                "dim_aut": int(fsh.dim_aut),
                "u": [float(x) for x in ch],
                "w_over_q": [float(x) for x in wq],
                "eigs": [float(x) for x in ev],
            }

        # Standard L (alpha_mult = 1.0, gm = 1.0)
        T_std, ch_std, rec_std = eval_point(1.0, 1.0, c_guess)
        # Also record power-associativity defect for the four positive standard-L counterexamples
        if rec_std["eigs"][0] > 0:
            rng_pa = np.random.default_rng(100 + m)
            pa_n, pa_d = 0.0, 0.0
            for _ in range(16):
                xv = rng_pa.standard_normal(m)
                xv /= np.linalg.norm(xv)
                x2 = np.einsum("abc,a,b->c", T_std, xv, xv)
                x3 = np.einsum("abc,a,b->c", T_std, x2, xv)
                x4a = np.einsum("abc,a,b->c", T_std, x2, x2)
                x4b = np.einsum("abc,a,b->c", T_std, x3, xv)
                pa_n += float(np.sum((x4a - x4b) ** 2))
                pa_d += float(np.sum(x4a ** 2))
            rec_std["power_assoc_def"] = float(np.sqrt(pa_n / pa_d))
        std_rows.append(rec_std)
        print(f"  [STD  ] {name:12s} m={m:2d} D={rec_std['D']:5d}: L={rec_std['E']:.8f} |g|={rec_std['grad_r']:.1e} h2={rec_std['h2']:.4f} J={rec_std['J_def']:.4f} aut={rec_std['dim_aut']:2d} lam_min={rec_std['eigs'][0]:+.6f}")

        # L_* (alpha_mult = 1.0, gm = 1.5) for the first positive standard-L rank in each family
        if (beta, n) in [(1, 10), (2, 7), (4, 6)]:
            _, _, rec_ls = eval_point(1.0, 1.5, ch_std, k_eigs=4)
            lstar_rows.append(rec_ls)
            print(f"  [L_*  ] {name:12s} m={m:2d}: E={rec_ls['E']:.8f} |g|={rec_ls['grad_r']:.1e} h2={rec_ls['h2']:.4f} aut={rec_ls['dim_aut']:2d} lam_min={rec_ls['eigs'][0]:+.6f}")

        # Low-alpha left conformal lifts at n = n_*(beta) + 1
        left_specs = {
            (1, 9): [(0.001, 1.0), (0.004, 1.0), (0.010, float(m * (m - 1))), (0.016, float(m * (m - 1)))],
            (2, 7): [(0.002, 1.0), (0.020, float(m * (m - 1)))],
            (4, 6): [(0.002, 1.0)],
        }
        for am, gm in left_specs.get((beta, n), []):
            if beta in (1, 2):
                ul = init_left_u(n, beta, gm)
                for sa in np.geomspace(1e-5, am, 20):
                    okl, ul, _, _, _ = newton_5d(float(n - 1), beta, float(sa), gm, ul)
                    assert okl, f"left init failed {name} am={sa}"
            else:
                e0 = np.zeros(m)
                e0[0] = 1.0
                wi = pack(sym3(np.einsum("a,bc->abc", e0, np.eye(m))))
                wi /= np.linalg.norm(wi)
                w0_v, _ = loss_and_grad(unpack(t0_vec, m), 0.0, 0.0)
                k = (m + 2.0) / 3.0
                u0 = (m - 1.0) / (m + 2.0)
                gv = gm * gstd
                u_st = (gv * k * k / (w0_v + gv * k * k)) * u0
                ul = B.T @ (np.sqrt(u_st) * t0_vec - np.sqrt(1.0 - u_st) * wi)
            _, _, rec_l = eval_point(am, gm, ul, k_eigs=4)
            left_rows.append(rec_l)
            print(f"  [LEFT ] {name:12s} m={m:2d} am={am:.3f} gm={gm:6.1f}: E={rec_l['E']:.6f} L0={rec_l['L_std']:.6f} |g|={rec_l['grad_r']:.1e} h2={rec_l['h2']:.4f} lam_min={rec_l['eigs'][0]:+.7f}")

        # High-alpha right branch ambient check on Sym_0(10, R) (m = 54)
        if (beta, n) == (1, 10):
            for gm in (100.0, float(m * (m - 1))):
                for am in (1.0, 50.0):
                    h2_t = 1.0 + 1.5 / gm
                    yg2 = -np.sqrt(h2_t / (2.0 * n))
                    cg2 = np.array([(2.0 - 1.0 / h2_t) * yg2, yg2, yg2, 1.0, 1.0]) * nrms
                    cg2 /= np.linalg.norm(cg2)
                    _, _, rec_h = eval_point(am, gm, cg2, k_eigs=4)
                    high_alpha_rows.append(rec_h)
                    print(f"  [HIGH ] {name:12s} m={m:2d} am={am:4.1f} gm={gm:6.1f}: E={rec_h['E']:.6f} |g|={rec_h['grad_r']:.1e} h2={rec_h['h2']:.5f} f_R={rec_h['f_R']:.2e} lam_min={rec_h['eigs'][0]:+.6f}")

        # Random geodesic kick tests under standard L (single fixed-seed direction per theta)
        if (beta, n) in [(2, 7), (1, 10), (2, 8)]:
            rng_k = np.random.default_rng(m)
            x0 = pack(T_std)
            v0 = rec_std["E"]

            def fg(x):
                r = float(np.linalg.norm(x))
                xh = x / r
                vv, gg = loss_and_grad(unpack(xh, m))
                gp = pack(gg)
                return float(vv), (gp - float(np.dot(gp, xh)) * xh) / r

            klist = []
            for th in (0.05, 0.15, 0.20, 0.25, 0.30):
                dv_r = rng_k.standard_normal(len(x0))
                dv_r -= np.dot(dv_r, x0) * x0
                dv_r /= np.linalg.norm(dv_r)
                res = minimize(fg, np.cos(th) * x0 + np.sin(th) * dv_r, method="L-BFGS-B", jac=True, options={"ftol": 0.0, "gtol": 1e-10, "maxiter": 500})
                xf = res.x / np.linalg.norm(res.x)
                gn_f = float(np.linalg.norm(fg(xf)[1]))
                returned = abs(float(res.fun) - v0) < 1e-8 * v0
                klist.append({"theta": th, "L_final": float(res.fun), "diff": float(res.fun - v0), "grad_r": gn_f, "nit": int(res.nit), "returned": returned})
            kick_rows[name] = klist
            summary_k = ", ".join(
                f"{r['theta']:.2f}:ret" if r["returned"] else f"{r['theta']:.2f}:{r['L_final']:.1e}"
                for r in klist
            )
            print(f"  [KICKS] {name:12s}: {summary_k}")

    return {
        "std_L": std_rows,
        "L_star": lstar_rows,
        "low_alpha_left": left_rows,
        "high_alpha_right": high_alpha_rows,
        "std_L_kicks": kick_rows,
    }


def solve_secondary_splits() -> list[dict]:
    """Secondary split (n - 2, 2) (symmetry O(n - 2) x O(2)) on Sym_0(10, R) and Sym_0(11, R) under standard L."""
    print("\n=== Secondary split (n - 2, 2) saddles under standard L ===")
    rows = []
    for n in (10, 11):
        d = n - 2
        Tj = make_sym_jordan(n)
        m_full = n * (n + 1) // 2
        m = m_full - 1
        Q = np.zeros((m_full, m))
        w_d = np.array([-float(d), -float(d)] + [2.0] * d)
        w_d /= np.linalg.norm(w_d)
        Q[:n, 0] = w_d
        Q[0, 1] = 1.0 / np.sqrt(2.0)
        Q[1, 1] = -1.0 / np.sqrt(2.0)
        for k in range(d - 1):
            Q[2:2 + k + 1, 2 + k] = 1.0
            Q[2 + k + 1, 2 + k] = -(k + 1)
            Q[:, 2 + k] /= np.linalg.norm(Q[:, 2 + k])
        idx, col = n, n - 1
        idx_s2, idx_b, idx_sd = [1], [], list(range(2, n - 1))
        for i in range(n):
            for j in range(i + 1, n):
                Q[idx, col] = 1.0
                if i < 2 and j < 2:
                    idx_s2.append(col)
                elif i < 2:
                    idx_b.append(col)
                else:
                    idx_sd.append(col)
                idx += 1
                col += 1
        T0 = np.einsum("ia,jb,kc,ijk->abc", Q, Q, Q, Tj, optimize=True)
        w = np.zeros(m)
        w[0] = 1.0
        P2 = np.zeros((m, m))
        P2[idx_s2, idx_s2] = 1.0
        Pb = np.zeros((m, m))
        Pb[idx_b, idx_b] = 1.0
        Pd = np.zeros((m, m))
        Pd[idx_sd, idx_sd] = 1.0

        def pb(A, Bm, C):
            return sym3(np.einsum("ia,jb,kc,ijk->abc", A, Bm, C, T0, optimize=True))

        cands = [
            np.einsum("a,b,c->abc", w, w, w),
            sym3(np.einsum("a,bc->abc", w, P2)),
            sym3(np.einsum("a,bc->abc", w, Pb)),
            sym3(np.einsum("a,bc->abc", w, Pd)),
            pb(P2, Pb, Pb),
            pb(Pd, Pb, Pb),
            pb(Pd, Pd, Pd),
        ]
        B = np.column_stack([pack(c_t) / np.linalg.norm(pack(c_t)) for c_t in cands])
        assert np.linalg.norm(B.T @ B - np.eye(7)) < 1e-12
        y_g = -np.sqrt(2.5 / (2.0 * n))
        T_seed = T0 + 3.0 * y_g * sym3(np.einsum("a,bc->abc", w, np.eye(m)))
        c0 = B.T @ pack(T_seed)
        c0 /= np.linalg.norm(c0)

        def fg7(c):
            r = float(np.linalg.norm(c))
            cc = c / r
            vv, gg = loss_and_grad(unpack(B @ cc, m))
            gc = B.T @ pack(gg)
            return float(vv), (gc - float(np.dot(gc, cc)) * cc) / r

        res = minimize(fg7, c0, method="BFGS", jac=True, options={"gtol": 1e-13, "maxiter": 600})
        Tf = unpack(B @ (res.x / np.linalg.norm(res.x)), m)
        st = riemannian_stats(Tf)
        fsh = FastSphereHessian(Tf)
        ev = fsh.smallest_normal_eigs(k=6, maxiter=5000, ncv=36)
        rec = {
            "name": f"Sym_0({n},R) ({d},2)",
            "n": n,
            "split": [d, 2],
            "m": m,
            "D": int(fsh.D),
            "L_std": float(st["L"]),
            "grad_r": float(st["grad_r"]),
            "h2": float(st["h2"]),
            "J_def": float(st["J_def"]),
            "dim_aut": int(fsh.dim_aut),
            "eigs": [float(x) for x in ev],
        }
        rows.append(rec)
        print(f"  {rec['name']:20s} m={m} D={fsh.D}: L={rec['L_std']:.8f} |g|={rec['grad_r']:.1e} aut={fsh.dim_aut} lam_min={ev[0]:+.6f}")
    return rows


def continue_left_branch(n: int, beta: int, gm: float, n_grid: int = 600, max_step_du: float = 0.03):
    """Strict step-controlled continuation from alpha = 0 to alpha = 1e4 * alpha_std."""
    d = float(n - 1)
    u = init_left_u(n, beta, gm)
    ok, u, ev, _, _ = newton_5d(d, beta, 0.0, gm, u)
    if not ok:
        return {"smooth": False, "fold_am": 0.0}
    min_ev = float(ev[0])
    min_am = 0.0
    max_du = 0.0
    am_prev = 0.0
    grid = np.concatenate([np.geomspace(1e-4, 2.0, n_grid), np.geomspace(2.0, 1e4, 80)[1:]])
    for am in grid:
        am_f = float(am)
        ok, un, evn, _, _ = newton_5d(d, beta, am_f, gm, u)
        du = float(np.linalg.norm(un - u)) if ok else 1.0
        if not ok or du > max_step_du:
            # Bisect exact fold between am_prev and am_f
            lo, hi = am_prev, am_f
            u_lo = u.copy()
            for _ in range(28):
                mid = 0.5 * (lo + hi)
                okm, um, _, _, _ = newton_5d(d, beta, mid, gm, u_lo)
                if okm and float(np.linalg.norm(um - u_lo)) <= max_step_du:
                    lo, u_lo = mid, um
                else:
                    hi = mid
            return {"smooth": False, "fold_am": lo}
        max_du = max(max_du, du)
        u = un
        am_prev = am_f
        if evn[0] < min_ev:
            min_ev = float(evn[0])
            min_am = am_f
    _, sc = scales_of(d, float(beta))
    _, wh, r0, h2, Rs = red_energy_5d(u / sc, d, beta, 1e4, gm)
    return {
        "smooth": True,
        "min_ev5": min_ev,
        "pinch_am": min_am,
        "max_du": max_du,
        "end_w_half": float(wh),
        "end_ric0_sq": float(r0),
        "end_h2": float(h2),
        "end_R0": float(Rs[0]),
    }


def solve_cusp_curves() -> dict:
    print("\n=== Step-controlled 5D fold trajectories and cusp curve n_cusp(g_m) ===")
    trajs = {}
    for beta, n_start, n_end in [(1, 9, 24), (2, 7, 19)]:
        for gm_lbl, gm in [("gm_1", 1.0), ("gm_1e4", 1e4)]:
            pts = []
            for n in range(n_start, n_end + 1):
                res = continue_left_branch(n, beta, gm, n_grid=700, max_step_du=0.02)
                m = int(n + 0.5 * beta * n * (n - 1) - 1)
                pts.append({"n": n, "m": m, **res})
            key = f"beta{beta}_{gm_lbl}"
            trajs[key] = pts
            folds = [(p["n"], round(p["fold_am"], 4)) for p in pts if not p["smooth"]]
            first_ok = next((p["n"] for p in pts if p["smooth"]), None)
            print(f"  {key:13s}: first_smooth={first_ok}, last_folds={folds[-4:]}")

    gms = [0.1, 0.25, 0.5, 1.0, 2.0, 5.0, 10.0, 50.0, 100.0, 1e4]
    cusps = {}
    for beta in (1, 2):
        rows = []
        n_start = 18 if beta == 1 else 13
        for gm in reversed(gms):
            for n in range(n_start, 60):
                res = continue_left_branch(n, beta, gm, n_grid=700, max_step_du=0.02)
                if res["smooth"]:
                    m = int(n + 0.5 * beta * n * (n - 1) - 1)
                    rows.append({"gm": gm, "n_cusp": n, "m_cusp": m, **res})
                    n_start = max(n_start, n - 1)
                    break
        rows.reverse()
        cusps[f"beta{beta}"] = rows
        print(f"  cusp beta={beta}: " + ", ".join(f"gm={r['gm']}:n={r['n_cusp']}({r['pinch_am']:.3f})" for r in rows))
    return {"trajectories": trajs, "cusp_table": cusps}


def main() -> None:
    t0 = time.time()
    out = {
        "self_test": self_test(),
        "ambient": solve_full_hessian_table(),
        "secondary_splits": solve_secondary_splits(),
        "cusps_5d": solve_cusp_curves(),
    }
    DATA.mkdir(exist_ok=True)
    out_path = DATA / "traceless_conformal_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\n[OK] Wrote {out_path} in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
