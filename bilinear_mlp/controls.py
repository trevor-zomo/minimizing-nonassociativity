"""Targeted follow-up controls for bilinear-curvature experiments:
1. True sparse superposition (forcing MSE << 1/(m+1) to see simplex vs Lorentzian cone).
2. True grokking trajectories hitting 100% held-out accuracy on Z11, Z12, A4, S4.
3. Embedding-gauge whitening & raw-A (unsymmetrized) Jordan defect for untied vs tied group MLPs.
4. Comparison of S4 (m=15, 24) to exact self-adjoint group algebra R[S4]_sa = R+R+Sym2+Sym3+Sym3.
"""
from __future__ import annotations

import json
from pathlib import Path
import numpy as np

from experiments import AdamW, group_table, softmax
from metrics import (
    analyze_tensor,
    bilinear_layer_tensor,
    gaussian_null_stats,
    make_jordan_sym,
    make_lorentzian,
    make_regular_simplex,
    symmetrize3,
)


def raw_jordan_defect(A: np.ndarray, n_samples: int = 96, seed: int = 0) -> float:
    """Scale-invariant Jordan defect [L_x, L_{x^2}] = 0 on the *unsymmetrized* bilinear algebra
    (x * y)_a = sum_{b,c} A_{abc} x_b y_c (with A symmetrized in b, c)."""
    m = A.shape[0]
    As = 0.5 * (A + A.transpose(0, 2, 1))
    nA = float(np.linalg.norm(As))
    if nA < 1e-14:
        return 0.0
    As = As / nA
    rng = np.random.default_rng(seed)
    X = rng.standard_normal((n_samples, m))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    Y = rng.standard_normal((n_samples, m))
    Y /= np.linalg.norm(Y, axis=1, keepdims=True)
    Lx = np.einsum("aij,kj->kai", As, X)  # (L_x)_{a, i} = sum_j A_{a, i, j} x_j
    Ly = np.einsum("aij,kj->kai", As, Y)
    X2 = np.einsum("kai,ki->ka", Lx, X)
    Lx2 = np.einsum("aij,kj->kai", As, X2)
    cj = Lx @ Lx2 - Lx2 @ Lx
    cxy = Lx @ Ly - Ly @ Lx
    num = float(np.mean(np.sum(cj * cj, axis=(1, 2))))
    den = float(np.mean(np.sum(cxy * cxy, axis=(1, 2))) * np.mean(np.sum(X2 * X2, axis=1)))
    return num / den if den > 1e-24 else 0.0


def raw_comm_ratio(A: np.ndarray, null_L_sym: float) -> float:
    """Normalized 0.5 * sum_{a,b} ||[L_a, L_b]||_F^2 on unsymmetrized algebra A."""
    As = 0.5 * (A + A.transpose(0, 2, 1))
    As = As / max(float(np.linalg.norm(As)), 1e-14)
    # L_a has entries (L_a)_{i, j} = As[i, a, j]
    Lmat = As.transpose(1, 0, 2)  # (a, i, j)
    P = np.einsum("aik,bkj->abij", Lmat, Lmat)
    R = P - P.transpose(1, 0, 2, 3)
    return 0.5 * float(np.sum(R * R)) / null_L_sym


def frame_metrics(E: np.ndarray) -> dict:
    """Measure geometry of unit-column encoder E (m, N): mean vector norm & off-diag cosine stats."""
    En = E / np.maximum(np.linalg.norm(E, axis=0, keepdims=True), 1e-8)
    mean_norm = float(np.linalg.norm(np.mean(En, axis=1)))
    G = En.T @ En
    off = G[~np.eye(G.shape[0], dtype=bool)]
    return {
        "mean_vec_norm": mean_norm,
        "cos_min": float(np.min(off)),
        "cos_mean": float(np.mean(off)),
        "cos_max": float(np.max(off)),
    }


def train_superpos_variant(
    m: int,
    n_feat: int,
    h: int,
    variant: str,
    p_active: float = 0.015,
    steps: int = 5000,
    batch: int = 512,
    lr: float = 6e-3,
    wd: float = 5e-4,
    seed: int = 0,
) -> tuple[dict, float, dict]:
    """Variants:
      - '1hot_sq': exact 1-sparse unit-magnitude feature z_i = 1 -> z_i^2 = 1 (zero interference in batch)
      - 'relu_sq': sparse non-neg z -> ReLU(Y @ E + b) predicting z^2 (Elhage-style readout!)
      - 'linear_signed': sparse bipolar z ~ {-1, +1}*U(0.5,1.5) -> Y @ E predicting z*|z| (odd!)
      - 'linear_nobias_sq': sparse non-neg z -> Y @ E (b=0) predicting z^2
    """
    rng = np.random.default_rng(seed)
    E = rng.standard_normal((m, n_feat))
    E /= np.linalg.norm(E, axis=0, keepdims=True)
    params = {
        "E": E,
        "W": rng.standard_normal((h, m)) * (0.6 / np.sqrt(m)),
        "V": rng.standard_normal((h, m)) * (0.6 / np.sqrt(m)),
        "D": rng.standard_normal((m, h)) * (0.6 / np.sqrt(h)),
        "b": np.zeros(n_feat),
    }
    opt = AdamW(params, lr=lr, wd=wd)

    def draw(bs, r):
        if variant == "1hot_sq":
            idx = r.integers(0, n_feat, size=bs)
            Z = np.zeros((bs, n_feat))
            Z[np.arange(bs), idx] = r.uniform(0.5, 1.5, size=bs)
            return Z, Z * Z
        mask = (r.random((bs, n_feat)) < p_active).astype(float)
        # Ensure each example has at least one active feature ~half the time when very sparse
        if variant == "linear_signed":
            sgn = r.choice([-1.0, 1.0], size=(bs, n_feat))
            Z = mask * sgn * r.uniform(0.4, 1.4, size=(bs, n_feat))
            return Z, Z * np.abs(Z)
        Z = mask * r.uniform(0.4, 1.4, size=(bs, n_feat))
        return Z, Z * Z

    use_relu = variant == "relu_sq"
    use_bias = variant in ("relu_sq",)
    for _ in range(steps):
        Z, Zt = draw(batch, rng)
        E_c, W, V, D, b = params["E"], params["W"], params["V"], params["D"], params["b"]
        X = Z @ E_c.T
        U1 = X @ W.T
        U2 = X @ V.T
        H = U1 * U2
        Y = H @ D.T
        pre = Y @ E_c + (b if use_bias else 0.0)
        Zhat = np.maximum(pre, 0.0) if use_relu else pre
        diff = (2.0 / batch) * (Zhat - Zt)
        if use_relu:
            diff = diff * (pre > 0.0)
        gb = np.sum(diff, axis=0) if use_bias else np.zeros_like(b)
        gE_out = Y.T @ diff
        gY = diff @ E_c.T
        gD = gY.T @ H
        gH = gY @ D
        gW = (gH * U2).T @ X
        gV = (gH * U1).T @ X
        gX = (gH * U2) @ W + (gH * U1) @ V
        gE_in = gX.T @ Z
        opt.step(params, {"E": gE_in + gE_out, "W": gW, "V": gV, "D": gD, "b": gb}, no_wd={"E", "b"})
        params["E"] /= np.maximum(np.linalg.norm(params["E"], axis=0, keepdims=True), 1e-8)

    Z, Zt = draw(4096, np.random.default_rng(seed + 7777))
    X = Z @ params["E"].T
    Y = ((X @ params["W"].T) * (X @ params["V"].T)) @ params["D"].T
    pre = Y @ params["E"] + (params["b"] if use_bias else 0.0)
    Zhat = np.maximum(pre, 0.0) if use_relu else pre
    rel_mse = float(np.sum((Zhat - Zt) ** 2) / max(np.sum(Zt ** 2), 1e-12))
    A, _ = bilinear_layer_tensor(params["W"], params["V"], params["D"])
    st = analyze_tensor(A, seed=seed)
    st["raw_J"] = raw_jordan_defect(A, seed=seed)
    return st, rel_mse, frame_metrics(params["E"])


def train_group_grok(
    gname: str,
    m: int,
    h: int,
    ordered: bool,
    tied: bool,
    train_frac: float,
    steps: int,
    lr: float,
    wd: float,
    seed: int = 0,
    snap_epochs: tuple[int, ...] = (),
):
    tbl = group_table(gname)
    G = tbl.shape[0]
    if ordered:
        pairs = [(a, b) for a in range(G) for b in range(G)]
    else:
        # Split on *unordered* pairs {a, b} so (b, a) never leaks (a, b) into test set!
        pairs = [(a, b) for a in range(G) for b in range(a, G)]
    rng = np.random.default_rng(seed)
    perm = rng.permutation(len(pairs))
    n_tr = int(round(train_frac * len(pairs)))
    tr_idx, te_idx = perm[:n_tr], perm[n_tr:]
    a_all = np.array([p[0] for p in pairs])
    b_all = np.array([p[1] for p in pairs])
    y_all = np.zeros((len(pairs), G))
    for i, (a, b) in enumerate(pairs):
        if ordered:
            y_all[i, tbl[a, b]] = 1.0
        else:
            y_all[i, tbl[a, b]] += 0.5
            y_all[i, tbl[b, a]] += 0.5

    params = {
        "E": rng.standard_normal((G, m)) * (0.9 / np.sqrt(m)),
        "W": rng.standard_normal((h, m)) * (0.8 / np.sqrt(m)),
        "V": rng.standard_normal((h, m)) * (0.8 / np.sqrt(m)),
        "D": rng.standard_normal((m, h)) * (0.8 / np.sqrt(h)),
    }
    if not tied:
        params["ER"] = rng.standard_normal((G, m)) * (0.9 / np.sqrt(m))
        params["U"] = rng.standard_normal((m, G)) * (0.9 / np.sqrt(m))
    opt = AdamW(params, lr=lr, wd=wd)
    a_tr, b_tr, y_tr = a_all[tr_idx], b_all[tr_idx], y_all[tr_idx]
    a_te, b_te, y_te = a_all[te_idx], b_all[te_idx], y_all[te_idx]
    B = len(tr_idx)
    null_L = gaussian_null_stats(m, n_draws=20, seed=100 + m)["L"]
    snaps = []

    def eval_acc(aa, bb, yy):
        E, W, V, D = params["E"], params["W"], params["V"], params["D"]
        if ordered and not tied:
            X1, X2 = E[aa], params["ER"][bb]
        else:
            X1 = X2 = E[aa] + E[bb]
        U = E.T if tied else params["U"]
        logits = (((X1 @ W.T) * (X2 @ V.T)) @ D.T) @ U
        probs = softmax(logits)
        if ordered:
            return float(np.mean(np.argmax(logits, axis=1) == np.argmax(yy, axis=1)))
        ent = -np.sum(np.where(yy > 0, yy * np.log(np.maximum(yy, 1e-12)), 0.0), axis=1)
        ce = -np.sum(yy * np.log(np.maximum(probs, 1e-12)), axis=1)
        return float(np.mean((ce - ent) < 0.15))

    def measure_with_whitening():
        W, V, D = params["W"], params["V"], params["D"]
        A, _ = bilinear_layer_tensor(W, V, D)
        st = analyze_tensor(A, seed=seed)
        st["L_over_null"] = st["L"] / null_L
        st["raw_J"] = raw_jordan_defect(A, seed=seed)
        st["raw_L_over_null"] = raw_comm_ratio(A, null_L)
        # Also pull back into whitened embedding basis S^{-1/2} where S = E^T E / G (for tied)
        if tied:
            E = params["E"]
            eigv, eigvec = np.linalg.eigh((E.T @ E) / G)
            if eigv[0] > 1e-6 * eigv[-1]:
                Sp = eigvec @ np.diag(np.sqrt(eigv)) @ eigvec.T
                Sm = eigvec @ np.diag(1.0 / np.sqrt(eigv)) @ eigvec.T
                # f_w(z) = S^{1/2} f(S^{-1/2} z)  (since readout is E^T Y = (E S^{-1/2})^T (S^{1/2} Y)!)
                Aw = np.einsum("ia,jb,kc,abc->ijk", Sp, Sm, Sm, A)
                stw = analyze_tensor(Aw, seed=seed)
                st["w_sym"] = stw["sym_frac"]
                st["w_h2"] = stw["h2"]
                st["w_L_over_null"] = stw["L"] / null_L
                st["w_fW"] = stw["f_weyl"]
                st["w_fRic"] = stw["f_ric"]
                st["w_fs"] = stw["f_scalar"]
                st["w_J"] = stw["jordan_defect"]
                st["w_raw_J"] = raw_jordan_defect(Aw, seed=seed)
                st["E_cond"] = float(np.sqrt(eigv[-1] / eigv[0]))
        return st

    snap_set = set(snap_epochs)
    for ep in range(steps + 1):
        if ep in snap_set:
            st = measure_with_whitening()
            st["ep"] = ep
            st["tr"] = eval_acc(a_tr, b_tr, y_tr)
            st["te"] = eval_acc(a_te, b_te, y_te) if len(te_idx) else st["tr"]
            snaps.append(st)
        if ep == steps:
            break
        E, W, V, D = params["E"], params["W"], params["V"], params["D"]
        if ordered and not tied:
            X1, X2 = E[a_tr], params["ER"][b_tr]
        else:
            X1 = X2 = E[a_tr] + E[b_tr]
        U = E.T if tied else params["U"]
        U1 = X1 @ W.T
        U2 = X2 @ V.T
        H = U1 * U2
        Y = H @ D.T
        probs = softmax(Y @ U)
        dlog = (probs - y_tr) / B
        gU = Y.T @ dlog
        gY = dlog @ U.T
        gD = gY.T @ H
        gH = gY @ D
        gW = (gH * U2).T @ X1
        gV = (gH * U1).T @ X2
        gX1 = (gH * U2) @ W
        gX2 = (gH * U1) @ V
        gE = np.zeros_like(E)
        grads = {"W": gW, "V": gV, "D": gD}
        if ordered and not tied:
            np.add.at(gE, a_tr, gX1)
            gER = np.zeros_like(E)
            np.add.at(gER, b_tr, gX2)
            grads["ER"] = gER
            grads["U"] = gU
        else:
            gX = gX1 + gX2
            np.add.at(gE, a_tr, gX)
            np.add.at(gE, b_tr, gX)
            gE += gU.T
        grads["E"] = gE
        opt.step(params, grads)
    return snaps


def exact_sa_group_algebra(gname: str) -> dict:
    """Exact self-adjoint subspace {x in R[G] : x_{g^{-1}} = x_g} with Jordan product 0.5*(xy+yx)."""
    tbl = group_table(gname)
    G = tbl.shape[0]
    # Find identity and inverses
    ident = [e for e in range(G) if np.all(tbl[e] == np.arange(G))][0]
    inv = [int(np.where(tbl[a] == ident)[0][0]) for a in range(G)]
    basis = []
    seen = set()
    for a in range(G):
        if a in seen:
            continue
        v = np.zeros(G)
        if inv[a] == a:
            v[a] = 1.0
            seen.add(a)
        else:
            v[a] = v[inv[a]] = 1.0 / np.sqrt(2.0)
            seen.add(a); seen.add(inv[a])
        basis.append(v)
    B = np.array(basis)  # (d_sa, G)
    d = B.shape[0]
    T = np.zeros((d, d, d))
    for i in range(d):
        for j in range(d):
            prod = np.zeros(G)
            for a in range(G):
                if B[i, a] == 0:
                    continue
                for b in range(G):
                    if B[j, b] == 0:
                        continue
                    c = B[i, a] * B[j, b]
                    prod[tbl[a, b]] += 0.5 * c
                    prod[tbl[b, a]] += 0.5 * c
            T[:, i, j] = B @ prod
    st = analyze_tensor(T)
    null_L = gaussian_null_stats(d, n_draws=16, seed=800 + d)["L"]
    st["L_over_null"] = st["L"] / null_L
    return st


def main():
    null6 = gaussian_null_stats(6, n_draws=30, seed=106)["L"]
    print("=== 1. TRUE SPARSE SUPERPOSITION CONTROLS (m=6, 3 seeds mean) ===")
    print(f"{'Variant':22s} | {'N':>2s} | {'mse':>6s} | {'sym':>4s} | {'h^2':>5s} | {'L/null':>6s} | {'f_W':>4s} | {'f_R':>4s} | {'f_s':>4s} | {'J_def':>5s} | {'|meanE|':>7s} | {'cos[min,max]':>13s}")
    print("-" * 116)
    sup_out = []
    for variant in ["1hot_sq", "relu_sq", "linear_nobias_sq", "linear_signed"]:
        for nf in [6, 7, 8, 12]:
            sts, mses, fms = [], [], []
            for s in [0, 1, 2]:
                st, mse, fm = train_superpos_variant(6, nf, h=28, variant=variant, steps=4500, lr=6e-3, wd=5e-4, seed=40 + s)
                sts.append(st); mses.append(mse); fms.append(fm)
            row = {
                "variant": variant, "m": 6, "N": nf,
                "mse": float(np.mean(mses)),
                "sym": float(np.mean([x["sym_frac"] for x in sts])),
                "h2": float(np.mean([x["h2"] for x in sts])),
                "L_over_null": float(np.mean([x["L"] for x in sts]) / null6),
                "f_W": float(np.mean([x["f_weyl"] for x in sts])),
                "f_R": float(np.mean([x["f_ric"] for x in sts])),
                "f_s": float(np.mean([x["f_scalar"] for x in sts])),
                "J_def": float(np.mean([x["jordan_defect"] for x in sts])),
                "meanE": float(np.mean([x["mean_vec_norm"] for x in fms])),
                "cos_min": float(np.mean([x["cos_min"] for x in fms])),
                "cos_max": float(np.mean([x["cos_max"] for x in fms])),
            }
            sup_out.append(row)
            print(
                f"{variant:22s} | {nf:2d} | {row['mse']:6.3f} | {row['sym']:4.2f} | {row['h2']:5.2f} | "
                f"{row['L_over_null']:6.3f} | {row['f_W']:4.2f} | {row['f_R']:4.2f} | {row['f_s']:4.2f} | "
                f"{row['J_def']:5.3f} | {row['meanE']:7.3f} | [{row['cos_min']:+.2f}, {row['cos_max']:+.2f}]"
            )

    print("\n=== 2. EXACT SELF-ADJOINT GROUP JORDAN ALGEBRAS R[G]_sa ===")
    sa_out = {}
    for gname in ["Z11", "S3", "D4", "Q8", "A4", "S4"]:
        st = exact_sa_group_algebra(gname)
        sa_out[gname] = st
        print(f"  R[{gname:3s}]_sa (m={st['m']:2d}): sym={st['sym_frac']:.3f} h^2={st['h2']:.3f} L/null={st['L_over_null']:.4f} (W={st['f_weyl']:.2f}, R={st['f_ric']:.2f}, s={st['f_scalar']:.2f}) J_def={st['jordan_defect']:.6f}")

    print("\n=== 3. TRUE GROKKING & WHITENED-GAUGE DIAGNOSTICS ===")
    grok_specs = [
        ("Z11", 12, 64, False, True, 0.70, 5000, 1e-2, 0.20, (0, 200, 800, 1500, 3000, 5000), "Z11 sym tied (m=12)"),
        ("Z17", 18, 96, False, True, 0.65, 5000, 1e-2, 0.20, (0, 200, 800, 1500, 3000, 5000), "Z17 sym tied (m=18)"),
        ("S4",  18, 128, False, True, 0.70, 5000, 1e-2, 0.12, (0, 200, 800, 1500, 3000, 5000), "S4 sym tied (m=18)"),
        ("S4",  24, 160, False, True, 0.70, 5000, 1e-2, 0.12, (0, 200, 800, 1500, 3000, 5000), "S4 sym tied (m=24)"),
        ("S4",  24, 160, True, False, 0.70, 5000, 1e-2, 0.25, (0, 200, 800, 1500, 3000, 5000), "S4 ord untied (m=24)"),
        ("Z17", 18, 128, True, False, 0.60, 5000, 1e-2, 0.30, (0, 200, 800, 1500, 3000, 5000), "Z17 ord untied (m=18)"),
    ]
    grok_out = {}
    for gname, m, h, ordered, tied, tf, stp, lr, wd, snaps_ep, label in grok_specs:
        snaps = train_group_grok(gname, m, h, ordered, tied, tf, stp, lr, wd, seed=11, snap_epochs=snaps_ep)
        grok_out[label] = snaps
        print(f"\n-- {label} (split={'ord' if ordered else 'unord'} {int(tf*100)}%, wd={wd}) --")
        for s in snaps:
            extra = ""
            if "w_J" in s:
                extra = f" || whitened(cond={s['E_cond']:.1f}): sym={s['w_sym']:.2f} h2={s['w_h2']:.2f} L/n={s['w_L_over_null']:.3f} J={s['w_J']:.3f} rJ={s['w_raw_J']:.3f}"
            print(
                f"  ep={s['ep']:4d} tr={s['tr']:.2f} te={s['te']:.2f} | sym={s['sym_frac']:.2f} "
                f"h2={s['h2']:.2f} L/n={s['L_over_null']:.3f} (W={s['f_weyl']:.2f},R={s['f_ric']:.2f},s={s['f_scalar']:.2f}) "
                f"J={s['jordan_defect']:.3f} rJ={s['raw_J']:.3f}{extra}"
            )

    # 4. Also check reference landmark for deformed Sym(9) at m=45!
    T_s9 = make_jordan_sym(9, traceless=False)
    st_s9 = analyze_tensor(T_s9, n_jordan_samples=64, seed=9)
    null45 = gaussian_null_stats(45, n_draws=6, seed=145)["L"]
    st_s9["L_over_null"] = st_s9["L"] / null45
    print(f"\n=== 4. HIGH-DIM LANDMARK Jordan Sym(9) (m=45) ===")
    print(f"  h^2={st_s9['h2']:.3f} L={st_s9['L']:.6f} L/null={st_s9['L_over_null']:.4f} (W={st_s9['f_weyl']:.3f}, R={st_s9['f_ric']:.3f}, s={st_s9['f_scalar']:.3f}) J_def={st_s9['jordan_defect']:.6f}")

    out_path = Path(__file__).resolve().parent.parent / "data" / "bilinear_controls_results.json"
    with out_path.open("w") as f:
        json.dump({"superpos": sup_out, "sa_group": sa_out, "grok": grok_out, "sym9_m45": st_s9}, f, indent=2)


if __name__ == "__main__":
    main()
