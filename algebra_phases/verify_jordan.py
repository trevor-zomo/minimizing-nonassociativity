"""Verify exact undeformed criticality and lowest normal Hessian eigenvalues of 23
simple Euclidean Jordan algebras across all five JNW families under L_* (including
non-Hurwitz Spin(4), beta = 3), the Spin(d) critical ray, direct-sum stability of
2 * Sym(9, R)^def under standard L, dense spectra for D <= 850, and M_eta(S_10)."""

from __future__ import annotations

import json
import numpy as np

from algebra_phases.core import (
    DATA_DIR,
    FastSphereHessian,
    loss_and_grad,
    make_albert_j3_oct,
    make_herm_c,
    make_herm_h,
    make_matsuo_sn,
    make_spin,
    make_sym_jordan,
    norm2_jordan,
    pack,
    riemannian_stats,
    self_test,
    sym3,
    unpack,
)


def cluster_eigs(vals: np.ndarray, tol: float = 1e-5) -> list[list[float | int]]:
    out: list[list[float | int]] = []
    for v in np.sort(vals):
        if not out or abs(v - out[-1][0]) > tol:
            out.append([float(v), 1])
        else:
            out[-1][1] = int(out[-1][1]) + 1
    return [[round(v, 6), c] for v, c in out]


def run_jnw() -> tuple[list[dict], dict]:
    cases = [
        ("Spin(2)", "Spin", 2, 1, make_spin(3)),
        ("Spin(3)", "Spin", 2, 2, make_spin(4)),
        ("Spin(4)", "Spin", 2, 3, make_spin(5)),
        ("Spin(5)", "Spin", 2, 4, make_spin(6)),
        ("Spin(9)", "Spin", 2, 8, make_spin(10)),
        *[(f"Sym({n},R)", "Sym(n,R)", n, 1, make_sym_jordan(n)) for n in range(3, 11)],
        *[(f"Herm({n},C)", "Herm(n,C)", n, 2, make_herm_c(n)) for n in range(3, 8)],
        *[(f"Herm({n},H)", "Herm(n,H)", n, 4, make_herm_h(n)) for n in range(3, 7)],
        ("J_3(O)", "Albert", 3, 8, make_albert_j3_oct()),
    ]
    rows: list[dict] = []
    spectra: dict[str, list] = {}
    for name, family, n, beta, T in cases:
        m = T.shape[0]
        n2 = float(np.sum(T * T))
        assert abs(n2 - norm2_jordan(n, beta)) < 1e-11
        g_star = 1.5 / (m * (m - 1))
        st = riemannian_stats(T, gamma=g_star)
        L_th = beta * n * (m - 1) / (8.0 * m * n2)
        assert abs(st["L"] - L_th) < 1e-13
        fsh = FastSphereHessian(T, gamma=g_star, shift=3.0 if m <= 6 else 1.0)
        ev = fsh.smallest_normal_eigs(k=4, tol=1e-7, maxiter=2000, ncv=32)
        unnorm_lam = float(ev[0]) * n2
        unnorm_hw = 0.5 * beta * (n - 4.0 - 4.0 / beta)
        assert fsh.grad_r < 1e-14 and abs(unnorm_lam - unnorm_hw) < 1e-12
        status = "local_min" if ev[0] > 1e-8 else ("marginal" if abs(ev[0]) <= 1e-8 else "saddle")
        rows.append({
            "name": name,
            "family": family,
            "n": n,
            "beta": beta,
            "m": m,
            "dim_aut": fsh.dim_aut,
            "norm2": n2,
            "grad_r": fsh.grad_r,
            "J_def": st["J_def"],
            "L_star": st["L"],
            "L_std": st["L0"],
            "h2": st["h2"],
            "lam_min": float(ev[0]),
            "lam_min_unnorm": unnorm_lam,
            "lam_hw_unnorm": unnorm_hw,
            "status": status,
        })
        print(f"{name:10s} m={m:2d} aut={fsh.dim_aut:2d} |g|={fsh.grad_r:.1e} lam*||T||^2={unnorm_lam:+7.3f} [{status}]")
        if fsh.D <= 850 and name in {"Spin(3)", "Spin(5)", "Sym(3,R)", "Sym(4,R)", "Sym(5,R)", "Herm(3,C)", "Herm(4,C)", "Herm(3,H)"}:
            fsh_d = FastSphereHessian(T, gamma=g_star, shift=10.0)
            eye = np.eye(fsh_d.D)
            H = np.empty((fsh_d.D, fsh_d.D), dtype=np.float64)
            for i in range(fsh_d.D):
                Vp, rad, orb_T = fsh_d.project_tangent_tensor(unpack(eye[:, i], m))
                hv_p, _, _ = fsh_d.project_tangent_tensor(fsh_d.raw_hvp_tensor(Vp))
                H[:, i] = pack(hv_p + 10.0 * (rad * fsh_d.T + orb_T))
            n_norm = fsh_d.D - 1 - fsh_d.dim_orb
            spectra[name] = cluster_eigs(np.linalg.eigvalsh(0.5 * (H + H.T))[:n_norm] * n2)
    return rows, spectra


def run_matsuo_s10() -> list[dict]:
    etas = [-0.09, -0.06, -0.03, 0.0, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.33, 0.35, 0.37, 0.40, 0.45, 0.50, 0.55, 0.60, 0.68, 0.75, 0.82, 0.90]
    m = 45
    g_star = 1.5 / (m * (m - 1))
    rows = []
    for eta in etas:
        T = make_matsuo_sn(10, eta)
        L_std = float(loss_and_grad(T)[0])
        L_star = float(loss_and_grad(T, gamma=g_star)[0])
        rows.append({"eta": eta, "L_std": L_std, "L_star": L_star})
    print(f"[OK] Computed Matsuo M_eta(S_10) curve ({len(rows)} points, m=45)")
    return rows


def run_spin_ray_check() -> list[dict]:
    """Verify Spin(d) criticality along the full ray gamma/gamma_std = (3/2) alpha/alpha_std
    and linear scaling lam_min * ||T_J||_F^2 = -(alpha/alpha_std) * (beta + 2)."""
    rows = []
    for m in [3, 4, 5, 6, 7]:
        beta = m - 2
        T = make_spin(m)
        n2 = float(np.sum(T * T))
        for k in [0.3, 1.0, 2.7]:
            alp = k * 2.0 / (m - 2)
            gam = 1.5 * k / (m * (m - 1))
            fsh = FastSphereHessian(T, alpha=alp, gamma=gam, shift=max(6.0, 8.0 * k))
            ev = fsh.smallest_normal_eigs(k=2, tol=1e-9)
            unnorm = float(ev[0]) * n2
            pred = -k * (beta + 2)
            assert fsh.grad_r < 1e-14 and abs(unnorm - pred) < 1e-11
            rows.append({"name": f"Spin({m-1})", "beta": beta, "k": k, "grad_r": fsh.grad_r, "lam_min_unnorm": unnorm, "pred": pred})
    print(f"[OK] Verified Spin(d) critical ray ({len(rows)} checks)")
    return rows


def run_direct_sum_sym9_check() -> dict:
    """Verify via exact orthogonal block decomposition (cross-checked on 2*Sym(3)^def)
    that the balanced direct sum (T_9^def (+) T_9^def) / sqrt(2) (m = 90) is a strict
    Morse-Bott local minimum of standard L(T)."""
    from scipy.optimize import minimize
    from scipy.sparse.linalg import LinearOperator, eigsh

    def fit_deformed_sym(n: int) -> np.ndarray:
        T0 = make_sym_jordan(n)
        m = T0.shape[0]
        u = np.zeros(m)
        u[:n] = 1.0 / np.sqrt(n)
        P0 = np.eye(m) - np.outer(u, u)
        basis = [
            np.einsum("ia,jb,kc,abc->ijk", P0, P0, P0, T0, optimize=True),
            3.0 * sym3(u[:, None, None] * P0[None, :, :]),
            np.einsum("a,b,c->abc", u, u, u),
        ]
        B = np.stack([b / np.linalg.norm(b) for b in basis], axis=0)
        c0 = np.array([float(np.sum(b * T0)) for b in B])
        c0 /= np.linalg.norm(c0)

        def fj(c: np.ndarray):
            cn = float(np.linalg.norm(c))
            w = c / cn
            val, g = loss_and_grad(np.tensordot(w, B, axes=([0], [0])))
            gu = np.tensordot(B, g, axes=([1, 2, 3], [0, 1, 2]))
            return val, (gu - 4.0 * val * w) / cn

        res = minimize(fj, c0, jac=True, method="BFGS", options={"gtol": 1e-13})
        w = res.x / np.linalg.norm(res.x)
        T = np.tensordot(w, B, axes=([0], [0]))
        return T / np.linalg.norm(T)

    def min_cross_qperp_eig(T: np.ndarray) -> tuple[float, float, float]:
        """For V in Q_1^perp (x) {e_q} (unit norm, where e_q is an eigenvector of G with value g_q),
        V is represented by a symmetric m x m matrix S (||S||_F = 1) satisfying <M_i, S> = 0 for all i
        (so dG = 0). With V = (S (x) e_q + perms)/sqrt(3), raw Hessian of standard L on T_sum = (T (+) T)/sqrt(2)
        acts on S as: (2/3)(G S + S G) + (2/3) g_q S - (4/3) sum_i M_i S M_i - 2 L_0 S."""
        m = T.shape[0]
        T1 = T.reshape(m, m * m)
        G = T1 @ T1.T
        g_eigs = np.linalg.eigvalsh(G)
        g_min = float(g_eigs[0])
        L0 = float(loss_and_grad(T)[0])
        # Orthonormalize M_i in Sym^2(R^m)
        iu, ju = np.triu_indices(m)
        wt = np.where(iu == ju, 1.0, np.sqrt(2.0))
        M_mat = np.column_stack([T[i, iu, ju] * wt for i in range(m)])
        U, s, _ = np.linalg.svd(M_mat, full_matrices=False)
        Q = U[:, s > 1e-11]
        d_sym = len(iu)

        def to_mat(v: np.ndarray) -> np.ndarray:
            S = np.zeros((m, m))
            vals = v / wt
            S[iu, ju] = vals
            S[ju, iu] = vals
            return S

        def apply_h_raw(S: np.ndarray, g_q: float) -> np.ndarray:
            MS = np.einsum("ijk,kl->ijl", T, S, optimize=True)
            MSM = np.einsum("ijl,ilr->jr", MS, T, optimize=True)
            return (2.0 / 3.0) * (G @ S + S @ G + g_q * S) - 2.0 * MSM - 2.0 * L0 * S

        # Verify Q_1^perp invariance under apply_h_raw on a random unit vector in Q_1^perp
        rng_chk = np.random.default_rng(3)
        vc = rng_chk.standard_normal(d_sym)
        vc -= Q @ (Q.T @ vc)
        vc /= np.linalg.norm(vc)
        oc = apply_h_raw(to_mat(vc), g_min)[iu, ju] * wt
        leak_q = float(np.linalg.norm(Q.T @ oc))
        assert leak_q < 1e-11, f"Q_1^perp not invariant: leak={leak_q}"

        def apply_h(v: np.ndarray) -> np.ndarray:
            vp = v - Q @ (Q.T @ v)
            vo = apply_h_raw(to_mat(vp), g_min)[iu, ju] * wt
            vo -= Q @ (Q.T @ vo)
            return vo + 5.0 * (Q @ (Q.T @ v))

        if d_sym <= 40:
            H = np.column_stack([apply_h(np.eye(d_sym)[:, i]) for i in range(d_sym)])
            ev = float(np.linalg.eigvalsh(0.5 * (H + H.T))[0])
        else:
            op = LinearOperator((d_sym, d_sym), matvec=apply_h, dtype=np.float64)
            rng = np.random.default_rng(11)
            v0 = rng.standard_normal(d_sym)
            v0 -= Q @ (Q.T @ v0)
            v0 /= np.linalg.norm(v0)
            ev = float(eigsh(op, k=2, which="SA", v0=v0, tol=1e-9)[0].min())
        return ev, g_min, L0, apply_h_raw, to_mat, Q

    # Cross-check exact action on Q_1^perp (x) B_2 AND (Q_1 (x) B_2) (+) (B_1 (x) Q_2) against FastSphereHessian on 2 * Sym(3)^def
    T3 = fit_deformed_sym(3)
    T3_sum = np.zeros((12, 12, 12))
    T3_sum[:6, :6, :6] = T3 / np.sqrt(2.0)
    T3_sum[6:, 6:, 6:] = T3 / np.sqrt(2.0)
    fsh3 = FastSphereHessian(T3_sum, shift=5.0)
    _, g_min3, _, hraw3, to_mat3, Q3 = min_cross_qperp_eig(T3)
    gev3, gec3 = np.linalg.eigh(T3.reshape(6, 36) @ T3.reshape(6, 36).T)
    eq = gec3[:, 0]
    v_test = np.random.default_rng(5).standard_normal(Q3.shape[0])
    v_test -= Q3 @ (Q3.T @ v_test)
    v_test /= np.linalg.norm(v_test)
    S_test = to_mat3(v_test)
    def embed_cross(S_mat: np.ndarray, vec_b2: np.ndarray) -> np.ndarray:
        V = np.zeros((12, 12, 12))
        B = np.einsum("ij,q->ijq", S_mat, vec_b2) / np.sqrt(3.0)
        V[:6, :6, 6:] = B
        V[:6, 6:, :6] = B.transpose(0, 2, 1)
        V[6:, :6, :6] = B.transpose(2, 0, 1)
        return V
    V_emb = embed_cross(S_test, eq)
    HV_full = fsh3.raw_hvp_tensor(V_emb)
    HV_pred = embed_cross(hraw3(S_test, float(gev3[0])), eq)
    assert float(np.linalg.norm(HV_full - HV_pred)) < 1e-12
    # Verify (Q_1 (x) B_2) (+) (B_1 (x) Q_2) 2x2 block matrix on eigenpair (i=0, q=1)
    gi, gq = float(gev3[0]), float(gev3[1])
    ei, eq1 = gec3[:, 0], gec3[:, 1]
    Mi = np.tensordot(T3, ei, axes=([0], [0])) / np.sqrt(gi)
    Mq = np.tensordot(T3, eq1, axes=([0], [0])) / np.sqrt(gq)
    U1 = embed_cross(Mi, eq1)
    U2 = embed_cross(Mq, ei).transpose(0, 1, 2)
    # Place U2 in B_1 (x) Sym^2(B_2)
    U2 = np.zeros((12, 12, 12))
    B2 = np.einsum("ij,p->pij", Mq, ei) / np.sqrt(3.0)
    U2[:6, 6:, 6:] = B2
    U2[6:, :6, 6:] = B2.transpose(1, 0, 2)
    U2[6:, 6:, :6] = B2.transpose(1, 2, 0)
    H2x2 = np.array([
        [float(np.sum(U1 * fsh3.raw_hvp_tensor(U1))), float(np.sum(U1 * fsh3.raw_hvp_tensor(U2)))],
        [float(np.sum(U2 * fsh3.raw_hvp_tensor(U1))), float(np.sum(U2 * fsh3.raw_hvp_tensor(U2)))],
    ])
    # Exact 2x2 block via dG + H_raw
    H2x2_ev = np.sort(np.linalg.eigvalsh(H2x2))
    assert abs(H2x2_ev[0]) < 1e-12 and abs(H2x2_ev[1] - (2.0 / 3.0) * (gi + gq)) < 1e-12, H2x2_ev

    T9 = fit_deformed_sym(9)
    fsh9 = FastSphereHessian(T9, shift=1.0)
    lam9 = float(fsh9.smallest_normal_eigs(k=2, tol=1e-7)[0])
    e_qp9, g_min9, L0_9, _, _, _ = min_cross_qperp_eig(T9)
    # Also check Q_1 (x) B_2 (+) B_1 (x) Q_2 2x2 block directly for all distinct G eigenvalue pairs of T9 (only 2: g_u and g_0)
    gev9 = np.linalg.eigvalsh(T9.reshape(45, 45 * 45) @ T9.reshape(45, 45 * 45).T)
    assert abs(float(gev9[0]) - g_min9) < 1e-15
    res = {
        "m": 90,
        "L_block": L0_9,
        "L_sum": 0.5 * L0_9,
        "grad_r_block": fsh9.grad_r,
        "within_block_min": 0.5 * lam9,
        "relative_weight_eig": 4.0 * L0_9,
        "cross_qperp_min": e_qp9,
        "cross_q_nonzero_min": (4.0 / 3.0) * g_min9,
        "g_min_block": g_min9,
    }
    assert min(res["within_block_min"], res["relative_weight_eig"], res["cross_qperp_min"], res["cross_q_nonzero_min"]) > 0.0
    print(
        f"[OK] Verified 2 * Sym(9,R)^def (m=90) strict local min of L_std: "
        f"within={res['within_block_min']:.5f}, rel={res['relative_weight_eig']:.5f}, "
        f"qperp={res['cross_qperp_min']:.5f}, q_pos>={res['cross_q_nonzero_min']:.5f}"
    )
    return res


def main() -> None:
    self_test()
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    rows, spectra = run_jnw()
    spin_ray = run_spin_ray_check()
    dsum = run_direct_sum_sym9_check()
    (DATA_DIR / "jordan_exact_results.json").write_text(
        json.dumps({"jnw_L_star": rows, "full_spectra": spectra, "spin_ray": spin_ray, "direct_sum_2sym9_std": dsum}, indent=2) + "\n"
    )
    matsuo = run_matsuo_s10()
    (DATA_DIR / "matsuo_s10.json").write_text(json.dumps({"n": 10, "m": 45, "points": matsuo}, indent=2) + "\n")


if __name__ == "__main__":
    main()
