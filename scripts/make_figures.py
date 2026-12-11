"""Generate all four 300-DPI figures for README.md and POST.md strictly from data/*.json."""

from __future__ import annotations

import json
from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
FIGS = ROOT / "figures"

INK = "#1b2430"
MUTED = "#5a6675"
GRID = "#e5e9ef"
BLUE = "#2563eb"
TEAL = "#0d9488"
AMBER = "#d97706"
CORAL = "#dc2626"
PURPLE = "#7c3aed"
SLATE = "#475569"
POS_BG = "#ecfdf5"
NEG_BG = "#fef2f2"


def setup_style() -> None:
    plt.rcParams.update({
        "figure.facecolor": "white",
        "axes.facecolor": "white",
        "axes.edgecolor": "#cbd5e1",
        "axes.linewidth": 0.9,
        "axes.labelcolor": INK,
        "axes.titlecolor": INK,
        "axes.titlesize": 11.5,
        "axes.titleweight": "bold",
        "axes.labelsize": 10,
        "xtick.color": MUTED,
        "ytick.color": MUTED,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "legend.frameon": True,
        "legend.facecolor": "white",
        "legend.edgecolor": "#e2e8f0",
        "legend.fontsize": 8.2,
        "font.family": "DejaVu Sans",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.color": GRID,
        "grid.linewidth": 0.7,
        "savefig.dpi": 300,
    })


def fig1_jnw_stability() -> None:
    jdata = json.loads((DATA / "jordan_exact_results.json").read_text())["jnw_L_star"]
    mdata = json.loads((DATA / "matsuo_s10.json").read_text())["points"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), gridspec_kw={"width_ratios": [1.18, 1.0]})

    ax1.axhspan(0, 2.75, color=POS_BG, alpha=0.75, zorder=0)
    ax1.axhspan(-10.8, 0, color=NEG_BG, alpha=0.55, zorder=0)
    ax1.axhline(0, color=INK, lw=1.0, ls="-", zorder=1)

    styles = {
        "Sym(n,R)": (BLUE, "o", r"$\mathrm{Sym}(n,\mathbb{R})$  ($\beta=1$, $n_\star=8$)"),
        "Herm(n,C)": (TEAL, "s", r"$\mathrm{Herm}(n,\mathbb{C})$  ($\beta=2$, $n_\star=6$)"),
        "Herm(n,H)": (AMBER, "^", r"$\mathrm{Herm}(n,\mathbb{H})$  ($\beta=4$, $n_\star=5$)"),
    }
    xs_line = np.linspace(2.6, 10.2, 200)
    for fam, beta in [("Sym(n,R)", 1), ("Herm(n,C)", 2), ("Herm(n,H)", 4)]:
        col, mk, lab = styles[fam]
        sub = [r for r in jdata if r["family"] == fam]
        ns = [r["n"] for r in sub]
        ys = [r["lam_min_unnorm"] for r in sub]
        mask = (0.5 * beta * (xs_line - 4.0 - 4.0 / beta)) <= 2.55
        ax1.plot(xs_line[mask], 0.5 * beta * (xs_line[mask] - 4.0 - 4.0 / beta), color=col, lw=1.35, ls="--", alpha=0.6, zorder=2)
        ax1.scatter(ns, ys, color=col, marker=mk, s=52, zorder=4, edgecolor="white", linewidth=0.6, label=lab)

    alb = next(r for r in jdata if r["family"] == "Albert")
    ax1.scatter([alb["n"]], [alb["lam_min_unnorm"]], color=CORAL, marker="D", s=62, zorder=5, edgecolor="white", lw=0.6, label=r"$J_3(\mathbb{O})$ Albert ($\beta=8$, $m=27$)")
    spins = [r for r in jdata if r["family"] == "Spin"]
    ax1.scatter([r["n"] for r in spins], [r["lam_min_unnorm"] for r in spins], color=PURPLE, marker="v", s=50, zorder=4, edgecolor="white", lw=0.6, label=r"Spin factors ($n=2$, $\beta=d-1$)")

    ax1.annotate("Sym(9)\n$m=45$", xy=(9, 0.5), xytext=(8.9, 1.42), fontsize=7.8, color=BLUE, ha="center",
                 arrowprops=dict(arrowstyle="-", color=BLUE, lw=0.75))
    ax1.annotate("Herm(7)\n$m=49$", xy=(7, 1.0), xytext=(7.3, 1.88), fontsize=7.8, color=TEAL, ha="center",
                 arrowprops=dict(arrowstyle="-", color=TEAL, lw=0.75))
    ax1.annotate("Herm(6,$\\mathbb{H}$)\n$m=66$", xy=(6, 2.0), xytext=(4.85, 1.05), fontsize=7.8, color=AMBER, ha="center",
                 arrowprops=dict(arrowstyle="-", color=AMBER, lw=0.75))
    ax1.text(1.78, 2.32, r"$\lambda_{\min} > 0$ (verified local minima)", fontsize=7.8, color="#065f46", style="italic")
    ax1.text(9.95, -9.95, "saddle", fontsize=8, color="#991b1b", style="italic", ha="right")
    ax1.text(3.25, -6.15, r"$J_3(\mathbb{O})$", fontsize=8, color=CORAL, va="center")
    ax1.text(2.0, -2.30, r"Spin(2..5)", fontsize=7.1, color=PURPLE, ha="center", va="center")
    ax1.text(2.22, -10.0, r"Spin(9)", fontsize=7.3, color=PURPLE, va="center")

    ax1.set_xlim(1.6, 10.45)
    ax1.set_ylim(-10.8, 2.75)
    ax1.set_xticks(range(2, 11))
    ax1.set_xlabel("Jordan rank  $n$")
    ax1.set_ylabel(r"Unnormalized $\lambda_{\min} \cdot \|T_J\|_F^2$")
    ax1.set_title(r"A.  Undeformed JNW spectrum under $\mathcal{L}_\star$")
    ax1.legend(loc="lower right", bbox_to_anchor=(0.99, 0.08))

    # Panel B: Matsuo curve M_eta(S_10), m = 45 (mark Sym(9) and L_* peak on L_*, where Sym(9) is exact critical)
    etas = [p["eta"] for p in mdata]
    l_std = [p["L_std"] * 1e3 for p in mdata]
    l_star = [p["L_star"] * 1e3 for p in mdata]
    ax2.plot(etas, l_std, color=INK, lw=2.0, label=r"Standard $\mathcal{L}$ ($\gamma = \gamma_{\mathrm{std}}$, peak $\eta \approx 0.37$)")
    ax2.plot(etas, l_star, color=BLUE, lw=1.6, ls="--", label=r"Shifted $\mathcal{L}_\star$ ($\gamma = \frac{3}{2}\gamma_{\mathrm{std}}$, peak $\eta \approx 0.35$)")

    def pt(target_eta: float, key: str) -> tuple[float, float]:
        p = min(mdata, key=lambda q: abs(q["eta"] - target_eta))
        return p["eta"], p[key] * 1e3

    peak_star = max((p for p in mdata if 0.1 <= p["eta"] <= 0.5), key=lambda p: p["L_star"])
    for (ex, ey), txt, offset, col in [
        (pt(0.0, "L_std"), "ODECO\n$\\eta=0$", (0.04, 2.2), "#065f46"),
        (pt(0.25, "L_star"), "Ising\n$\\eta=1/4$", (-0.12, 2.6), PURPLE),
        ((peak_star["eta"], peak_star["L_star"] * 1e3), f"$\\mathcal{{L}}_\\star$ peak\n$\\eta={peak_star['eta']:.2f}$", (0.02, 2.7), MUTED),
        (pt(0.50, "L_star"), "exact Sym(9,$\\mathbb{R}$)\n$\\eta=1/2$ (crit. of $\\mathcal{L}_\\star$)", (0.19, -2.9), BLUE),
    ]:
        ax2.scatter([ex], [ey], color=col, s=46, zorder=5, edgecolor="white", lw=0.6)
        ax2.annotate(txt, xy=(ex, ey), xytext=(ex + offset[0], ey + offset[1]), fontsize=7.6, color=col, ha="center",
                     arrowprops=dict(arrowstyle="-", color=col, lw=0.75))

    ax2.set_xlim(-0.12, 0.94)
    ax2.set_ylim(-0.6, 18.2)
    ax2.set_xlabel(r"Matsuo fusion parameter  $\eta$")
    ax2.set_ylabel(r"Curvature energy  ($\times 10^{-3}$)")
    ax2.set_title(r"B.  Matsuo curve $M_\eta(S_{10})$ ($m = 45$)")
    ax2.legend(loc="upper left", fontsize=7.6)

    fig.tight_layout(w_pad=2.4)
    fig.savefig(FIGS / "01_jnw_stability.png", bbox_inches="tight")
    plt.close(fig)


def fig2_triang_mode_crossing() -> None:
    low = json.loads((DATA / "triang_low_results.json").read_text())["rows"]
    tf = json.loads((DATA / "triang_flow_results.json").read_text())
    hi_tight = tf["tight_eigs"]
    hi_17 = tf["hi"][0]
    flows = tf["flows"]
    n_flow_tot = len(flows)
    n_flow_odeco = sum(1 for r in flows if r["L_final"] < 1e-4)
    hi_std = {r["n"]: r for r in json.loads((DATA / "triang_hi_results.json").read_text())["std"]}

    all_n = [r["n"] for r in low] + [r["n"] for r in hi_tight] + [hi_17["n"]]
    all_min = [r["eigs_over_L"][0] for r in low] + [r["eigs_over_L"][0] for r in hi_tight] + [hi_17["eigs_over_L"][0]]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), gridspec_kw={"width_ratios": [1.0, 1.18]})

    ax1.axhspan(0, 0.85, color=POS_BG, alpha=0.75, zorder=0)
    ax1.axhspan(-9.8, 0, color=NEG_BG, alpha=0.5, zorder=0)
    ax1.axhline(0, color=INK, lw=1.0, zorder=1)
    ax1.plot(all_n, all_min, color=INK, lw=1.9, marker="o", ms=5.5, zorder=4, label=r"$\lambda_{\min} / \mathcal{L}$ (full ambient)")
    n_fit = np.array([11, 12, 13, 14], dtype=float)
    y_fit = np.array([all_min[all_n.index(int(k))] for k in n_fit])
    slope, intercept = np.polyfit(n_fit, y_fit, 1)
    nx = np.linspace(11, 16.3, 50)
    ax1.plot(nx, slope * nx + intercept, color=CORAL, ls=":", lw=1.4, label="linear trend from $n=11..14$")
    ax1.add_patch(plt.Rectangle((11.75, -2.05), 5.5, 2.65, fill=False, edgecolor=BLUE, lw=1.0, ls="--", zorder=3))
    ax1.text(14.5, -2.42, "zoom in B", fontsize=7.8, color=BLUE, ha="center")
    ax1.annotate(f"{n_flow_odeco}/{n_flow_tot} leading-mode flows\n($n=11..15$) → ODECO", xy=(15, -0.2283), xytext=(11.3, -5.8),
                 fontsize=7.6, color=SLATE, ha="center",
                 bbox=dict(boxstyle="round,pad=0.3", fc="#f8fafc", ec="#cbd5e1", lw=0.7),
                 arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8, connectionstyle="arc3,rad=0.18"))
    ax1.set_xlim(6.6, 17.5)
    ax1.set_ylim(-9.75, 0.8)
    ax1.set_xticks(range(7, 18))
    ax1.set_xlabel(r"$n$  in  $T(n) = \mathbb{R}\!\cdot\!1 \oplus [n-2, 2]$")
    ax1.set_ylabel(r"Smallest normal ratio  $\lambda_{\min} / \mathcal{L}$")
    ax1.set_title(r"A.  Full ambient trajectory ($m = 15$ to $120$)")
    ax1.legend(loc="lower right")

    ax2.axhspan(0, 0.65, color=POS_BG, alpha=0.75, zorder=0)
    ax2.axhspan(-2.05, 0, color=NEG_BG, alpha=0.5, zorder=0)
    ax2.axhline(0, color=INK, lw=1.0, zorder=1)

    by_n = {r["n"]: r for r in hi_tight}

    def distinct(vals: list[float]) -> list[float]:
        out: list[float] = []
        for v in sorted(vals):
            if not out or abs(v - out[-1]) > 1e-3:
                out.append(v)
        return out

    harm_n = [12, 13, 14, 15]
    harm_y = [distinct(by_n[12]["eigs_over_L"])[0], distinct(by_n[13]["eigs_over_L"])[0],
              distinct(by_n[14]["eigs_over_L"])[0], distinct(by_n[15]["eigs_over_L"])[1]]
    trace_n = [14, 15, 16, 17]
    trace_y = [distinct(by_n[14]["eigs_over_L"])[1], distinct(by_n[15]["eigs_over_L"])[0],
               distinct(by_n[16]["eigs_over_L"])[0], distinct(hi_17["eigs_over_L"])[0]]
    tiny_n = [14, 15, 16, 17]
    tiny_y = [hi_std[14]["eigs"][2] / hi_std[14]["L"], distinct(by_n[15]["eigs_over_L"])[2],
              distinct(by_n[16]["eigs_over_L"])[1], distinct(hi_17["eigs_over_L"])[1]]
    pos_n = [14, 15, 16, 17]
    pos_y = [hi_std[14]["eigs"][3] / hi_std[14]["L"], distinct(by_n[15]["eigs_over_L"])[3],
             hi_std[16]["eigs"][2] / hi_std[16]["L"], distinct(hi_17["eigs_over_L"])[2]]

    ax2.plot(harm_n, harm_y, color=BLUE, lw=2.0, marker="o", ms=6, label=r"Dominant trace-free mode ($dh_V = 0$)")
    ax2.plot(trace_n, trace_y, color=CORAL, lw=2.1, marker="s", ms=6, label=r"Persistent trace-coupled mode ($dh_V \approx 0.003\text{–}0.009$)")
    ax2.plot(tiny_n, tiny_y, color=AMBER, lw=1.7, marker="^", ms=5.8, label=r"Secondary tiny mode ($-0.020 \to -0.012$)")
    ax2.scatter(pos_n, pos_y, facecolors="white", edgecolors=TEAL, s=54, lw=1.6, zorder=5, label="Lowest positive cluster returned")

    for xi, yi in zip(trace_n, trace_y):
        ax2.text(xi, yi - 0.145, f"{yi:.3f}", fontsize=7.5, color=CORAL, ha="center")
    # Dashed arrow going upward-right from (15, -0.168) across 0
    ax2.annotate("", xy=(15.93, pos_y[2] - 0.04), xytext=(15.05, harm_y[-1] + 0.03),
                 arrowprops=dict(arrowstyle="->", color=BLUE, lw=1.1, ls="--", alpha=0.8))
    ax2.text(13.95, 0.22, "trace-free branch\ncrosses 0 past $n=15$", fontsize=7.3, color=BLUE, ha="center")
    ax2.text(17, tiny_y[-1] - 0.095 if abs(tiny_y[-1] - trace_y[-1]) > 0.25 else tiny_y[-1] + 0.075,
             f"{tiny_y[-1]:.4f}", fontsize=7.3, color=AMBER, ha="center")
    ax2.text(12.0, 0.50, "$m$: 55 → 120 ($D = 295{,}240$); $k=8$ window enters red/amber at $n=14$", fontsize=7.2, color=MUTED)

    ax2.set_xlim(11.75, 17.35)
    ax2.set_ylim(-2.05, 0.62)
    ax2.set_xticks(range(12, 18))
    ax2.set_xlabel(r"$n$")
    ax2.set_ylabel(r"Normal eigenvalue ratio  $\lambda / \mathcal{L}$")
    ax2.set_title("B.  Mode crossing that keeps $T(n)$ a saddle")
    ax2.legend(loc="lower right", fontsize=7.7)

    fig.tight_layout(w_pad=2.4)
    fig.savefig(FIGS / "02_triang_mode_crossing.png", bbox_inches="tight")
    plt.close(fig)


def fig3_alpha_phase_diagram() -> None:
    adata = json.loads((DATA / "alpha_bifurcation_results.json").read_text())
    fc = adata["fold_curve_n2000"]
    amb = adata["sym9_ambient"]
    bas = adata["sym9_basin_radius"]

    # Compute random-start count strictly from saved JSON files
    rb = json.loads((DATA / "random_basins.json").read_text())
    all_runs = [r for rows in rb.values() for r in rows]
    ms_seen = sorted(int(k) for k in rb.keys())
    m45_path = DATA / "random_basins_m45.json"
    has_biased = False
    if m45_path.exists():
        rb45 = json.loads(m45_path.read_text())["runs"]
        for loss_dict in rb45.values():
            for rows in loss_dict.values():
                all_runs.extend(rows)
        has_biased = True
    n_tot = len(all_runs)
    n_odeco = sum(1 for r in all_runs if r["L"] <= 1e-4)

    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(13.2, 4.15))

    gx = np.geomspace(0.18, 60.0, 200)
    ax1.plot(gx, gx / (2.0 * gx + 3.0), color=INK, lw=1.9, label=r"$\frac{g_m}{2g_m + 3}$ (asymptotic)", zorder=2)
    gms = [r["gm"] for r in fc]
    ax1.scatter(gms, [r["ac_R"] for r in fc], color=BLUE, marker="o", s=38, zorder=4, label=r"$\mathbb{R}$ ($n=2000$)")
    ax1.scatter(gms, [r["ac_C"] for r in fc], color=TEAL, marker="s", s=30, zorder=5, facecolors="none", lw=1.3, label=r"$\mathbb{C}$ ($n=2000$)")
    ax1.scatter(gms, [r["ac_H"] for r in fc], color=AMBER, marker="+", s=55, zorder=6, lw=1.3, label=r"$\mathbb{H}$ ($n=2000$)")
    ax1.axhline(0.5, color=MUTED, ls="--", lw=0.9)
    ax1.text(0.21, 0.512, "asymptote 1/2", fontsize=7.6, color=MUTED)
    for g0, lbl, xy_txt in [(1.0, r"$\gamma_{\mathrm{std}}$ (1/5)", (2.15, 0.08)), (1.5, r"$\gamma_\star$ (1/4)", (0.62, 0.345))]:
        y0 = g0 / (2.0 * g0 + 3.0)
        ax1.axvline(g0, color="#cbd5e1", lw=0.85, ls=":")
        ax1.annotate(lbl, xy=(g0, y0), xytext=xy_txt, fontsize=7.6, color=SLATE, ha="center",
                     arrowprops=dict(arrowstyle="-", color=SLATE, lw=0.75))
    ax1.set_xscale("log")
    ax1.set_xlim(0.18, 60.0)
    ax1.set_ylim(0.0, 0.56)
    ax1.set_xlabel(r"Scalar weight multiplier  $g_m = m(m-1)\gamma$")
    ax1.set_ylabel(r"Fold ratio  $\alpha_c / \alpha_{\mathrm{std}}$")
    ax1.set_title("A.  Universal large-$n$ fold")
    ax1.legend(loc="lower right", fontsize=7.7)

    ax2.axhspan(0, 12, color=POS_BG, alpha=0.75, zorder=0)
    ax2.axhspan(-62, 0, color=NEG_BG, alpha=0.48, zorder=0)
    ax2.axhline(0, color=INK, lw=0.95, zorder=1)
    g1 = sorted(amb["gm_1"], key=lambda r: r["alpha_mult"])
    gbig = sorted(amb["gamma_1"], key=lambda r: r["alpha_mult"])
    ax2.plot([r["alpha_mult"] for r in g1], [r["lam_min"] * 1e3 for r in g1], color=BLUE, lw=2.0, marker="o", ms=4.5, label=r"$\gamma = \gamma_{\mathrm{std}}$ (fold $0.177\times$)")
    ax2.plot([r["alpha_mult"] for r in g1], [r["lam6_pred"] * 1e3 for r in g1], color=BLUE, lw=1.15, ls="--", alpha=0.7, label=r"analytic $\lambda_{[6]}$ ($\gamma_{\mathrm{std}}$)")
    ax2.plot([r["alpha_mult"] for r in gbig], [r["lam_min"] * 1e3 for r in gbig], color=AMBER, lw=1.8, marker="s", ms=4.2, label=r"$\gamma = 1.0$ ($h^2 \approx 1$)")
    ax2.plot([r["alpha_mult"] for r in gbig], [r["lam6_pred"] * 1e3 for r in gbig], color=AMBER, lw=1.15, ls=":", alpha=0.85, label=r"analytic $\lambda_{[6]}$ ($\gamma = 1.0$)")
    ax2.axvline(amb["fold_gm1"], color=BLUE, lw=0.9, ls=":")
    ax2.axvline(1.0, color="#cbd5e1", lw=0.9, ls=":")
    ax2.set_xlim(0.0, 1.25)
    ax2.set_ylim(-60, 11)
    ax2.set_xlabel(r"Traceless-Ricci ratio  $\alpha / \alpha_{\mathrm{std}}$")
    ax2.set_ylabel(r"Ambient $\lambda_{\min}$ on $\mathrm{Sym}(9,\mathbb{R})$ ($\times 10^{-3}$)")
    ax2.set_title(r"B.  Instability precedes the fold")
    ax2.legend(loc="lower right", fontsize=7.6)

    th = bas["thetas"]
    tr = float(bas["trials"])
    ax3.plot(th, [c / tr for c in bas["curves"]["L_std"]], color=INK, lw=2.4, marker="o", ms=6.2, label=r"$\mathcal{L}_{\mathrm{std}}$ ($1\times, 1\times$)")
    ax3.plot(th, [c / tr for c in bas["curves"]["L_star"]], color=BLUE, lw=1.6, ls="--", marker="s", ms=4.6, label=r"$\mathcal{L}_\star$ ($1\times, 1.5\times$)")
    ax3.plot(th, [c / tr for c in bas["curves"]["low_alpha_0.15x"]], color=CORAL, lw=2.0, marker="^", ms=5.8, label=r"low-$\alpha$ ($0.15\times, 1\times$)")
    kind_txt = "random &\ntrace-biased starts" if has_biased else "random starts"
    ax3.text(0.378, 0.44, f"{n_odeco}/{n_tot} saved {kind_txt}\n($m={ms_seen[0]}..{ms_seen[-1]}$)\n→ ODECO", fontsize=7.2, color=SLATE, ha="center",
             bbox=dict(boxstyle="round,pad=0.28", fc="#f8fafc", ec="#cbd5e1", lw=0.7))
    ax3.set_xlim(0.02, 0.48)
    ax3.set_ylim(-0.08, 1.12)
    ax3.set_yticks([0.0, 0.25, 0.5, 0.75, 1.0])
    ax3.set_yticklabels(["0/4", "1/4", "2/4", "3/4", "4/4"])
    ax3.set_xlabel(r"Geodesic perturbation angle $\theta$ (rad)")
    ax3.set_ylabel(r"Runs trapped at nonzero $\mathcal{L}$")
    ax3.set_title(r"C.  $\mathrm{Sym}(9,\mathbb{R})$ capture radius ($D=16{,}215$)")
    ax3.legend(loc="upper right", fontsize=7.8)

    fig.tight_layout(w_pad=2.1)
    fig.savefig(FIGS / "03_alpha_phase_diagram.png", bbox_inches="tight")
    plt.close(fig)


def fig4_bilinear_mlp() -> None:
    cdata = json.loads((DATA / "bilinear_controls_results.json").read_text())
    sup = cdata["superpos"]
    grok = cdata["grok"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.35))

    variants = [
        ("relu_sq", CORAL, "o", "ReLU + bias readout (MSE 0.012 at $N=7$)"),
        ("1hot_sq", SLATE, "^", "Linear 1-hot, no bias (rank ceiling)"),
        ("linear_nobias_sq", BLUE, "s", "Linear sparse, no bias (rank ceiling)"),
    ]
    ax1.axhline(1.0, color=MUTED, ls="--", lw=1.0, label=r"Gaussian $\mathrm{Sym}^3$ null (1.0)")
    ax1.axhline(0.254, color=TEAL, ls=":", lw=1.25, label="Regular 6-simplex floor (0.254)")
    ax1.axvline(6, color="#cbd5e1", lw=0.9, ls="-.")
    for var, col, mk, lab in variants:
        sub = sorted([r for r in sup if r["variant"] == var], key=lambda r: r["N"])
        ns = [r["N"] for r in sub]
        ys = [r["L_over_null"] for r in sub]
        ax1.plot(ns, ys, color=col, lw=2.0, marker=mk, ms=6, label=lab)
        if var == "relu_sq":
            for r, dx, dy, ha in zip(sub, [0.22, 0.0, 0.0, 0.0], [0.02, 0.09, -0.17, -0.17], ["left", "center", "center", "center"]):
                ax1.text(r["N"] + dx, r["L_over_null"] + dy, f"sym={r['sym']:.2f}", fontsize=7.4, color=CORAL, ha=ha)
    ax1.text(6.08, 1.98, "capacity $N = m$", fontsize=7.6, color=MUTED)
    ax1.set_xlim(5.5, 12.6)
    ax1.set_ylim(-0.05, 2.12)
    ax1.set_xticks([6, 7, 8, 12])
    ax1.set_xlabel("Packed features  $N$  ($m = 6$, 3-seed mean)")
    ax1.set_ylabel(r"Symmetrized curvature  $\mathcal{L}(\mathrm{sym}_3\,A) / \mathcal{L}_{\mathrm{null}}$")
    ax1.set_title(r"A.  Superposition readout change past $N = m$")
    ax1.legend(loc="center right", bbox_to_anchor=(0.99, 0.56), fontsize=7.7)

    ax2_r = ax2.twinx()
    ax2_r.spines["top"].set_visible(False)
    ax2_r.spines["right"].set_color("#cbd5e1")
    ax2_r.grid(False)
    for key, col, lbl in [
        ("Z17 ord untied (m=18)", BLUE, r"$\mathbb{Z}_{17}$ ($m=18$)"),
        ("S4 ord untied (m=24)", AMBER, r"$S_4$ ($m=24$)"),
    ]:
        traj = grok[key]
        eps = [p["ep"] for p in traj]
        jdef = [p["jordan_defect"] for p in traj]
        te = [p["te"] for p in traj]
        ax2.plot(eps, jdef, color=col, lw=2.0, marker="o", ms=4.8, label=f"{lbl}  $J_{{\\mathrm{{sq}}}}$")
        ax2_r.plot(eps, te, color=col, lw=1.4, ls="--", marker="x", ms=4.5, alpha=0.75, label=f"{lbl}  test acc")

    ax2.axhline(0.0, color=TEAL, lw=1.2, ls=":")
    ax2.text(2900, 0.22, r"exact Jordan ($J_{\mathrm{sq}} = 0$)", fontsize=7.7, color=TEAL, ha="center")
    ax2.set_xlabel("Training epoch (AdamW)")
    ax2.set_ylabel(r"Squared Jordan ratio  $J_{\mathrm{sq}}(T)$ (unbounded)")
    ax2_r.set_ylabel("Test accuracy (dashed)", color=MUTED)
    ax2.set_ylim(-0.25, 8.3)
    ax2_r.set_ylim(-0.04, 1.13)
    ax2.set_title("B.  Untied group grokking stays non-Jordan")

    h1, l1 = ax2.get_legend_handles_labels()
    h2, l2 = ax2_r.get_legend_handles_labels()
    ax2.legend(h1 + h2, l1 + l2, loc="upper right", bbox_to_anchor=(0.99, 0.87), fontsize=7.6)

    fig.tight_layout(w_pad=2.6)
    fig.savefig(FIGS / "04_bilinear_mlp_falsification.png", bbox_inches="tight")
    plt.close(fig)


def fig5_conformal_cusp() -> None:
    d = json.loads((DATA / "traceless_conformal_results.json").read_text())
    std = d["ambient"]["std_L"]
    sec = d["secondary_splits"]
    trajs = d["cusps_5d"]["trajectories"]
    cusps = d["cusps_5d"]["cusp_table"]

    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(13.4, 4.25))

    # Panel A: Full ambient lam_min of J_n(F_beta)_0^def under standard L
    ax1.axhspan(0, 4.5, color=POS_BG, alpha=0.75, zorder=0)
    ax1.axhspan(-10.4, 0, color=NEG_BG, alpha=0.52, zorder=0)
    ax1.axhline(0, color=INK, lw=1.0, zorder=1)
    fam_cfg = [
        (1, BLUE, "o", r"$\mathrm{Sym}_0(n,\mathbb{R})^{\mathrm{def}}$ ($n=9,10$)"),
        (2, TEAL, "s", r"$\mathrm{Herm}_0(n,\mathbb{C})^{\mathrm{def}}$ ($n=6,7,8$)"),
        (4, AMBER, "^", r"$\mathrm{Herm}_0(n,\mathbb{H})^{\mathrm{def}}$ ($n=5,6$)"),
    ]
    for beta, col, mk, lab in fam_cfg:
        sub = sorted([r for r in std if r["beta"] == beta], key=lambda r: r["m"])
        ax1.plot([r["m"] for r in sub], [r["eigs"][0] * 1e3 for r in sub], color=col, lw=1.6, ls="--", alpha=0.7, zorder=2)
        ax1.scatter([r["m"] for r in sub], [r["eigs"][0] * 1e3 for r in sub], color=col, marker=mk, s=56, zorder=4, edgecolor="white", lw=0.6, label=lab)
    ax1.scatter([r["m"] for r in sec], [r["eigs"][0] * 1e3 for r in sec], color=CORAL, marker="X", s=68, zorder=5, edgecolor="white", lw=0.5, label=r"Split $(n{-}2,2)$ saddles")

    by_name = {r["name"]: r for r in std}
    annots = [
        ("Herm_0(7,C)", "Herm₀(7,ℂ)\n$m=48$", (41.8, 2.75), TEAL),
        ("Sym_0(10,R)", "Sym₀(10,ℝ)\n$m=54$", (53.0, 2.95), BLUE),
        ("Herm_0(8,C)", "Herm₀(8,ℂ)\n$m=63$", (62.2, 3.68), TEAL),
        ("Herm_0(6,H)", "Herm₀(6,ℍ)\n$m=65$", (65.4, 0.24), AMBER),
    ]
    for nm, txt, xyt, col in annots:
        r = by_name[nm]
        ax1.annotate(txt, xy=(r["m"], r["eigs"][0] * 1e3), xytext=xyt, fontsize=6.9, color=col, ha="center",
                     arrowprops=dict(arrowstyle="-", color=col, lw=0.7))
    ax1.text(33.2, 4.02, r"$\lambda_{\min} > 0$ (strict minima of std $\mathcal{L}$)", fontsize=7.1, color="#065f46", style="italic")
    ax1.set_xlim(32.0, 70.4)
    ax1.set_ylim(-10.4, 4.5)
    ax1.set_xlabel(r"Dimension  $m = \dim J_n(\mathbb{F}_\beta) - 1$")
    ax1.set_ylabel(r"Ambient $\lambda_{\min}$ under std $\mathcal{L}$ ($\times 10^{-3}$)")
    ax1.set_title(r"A.  New standard-$\mathcal{L}$ minima ($m = 48..65$)")
    ax1.legend(loc="lower left", fontsize=6.9)

    # Panel B: Left fold alpha_left / alpha_std vs n terminating at cusp stars
    tcfg = [
        ("beta1_gm_1", BLUE, "o", "-", r"$\mathbb{R}$, $g_m=1$"),
        ("beta1_gm_1e4", BLUE, "s", "--", r"$\mathbb{R}$, $g_m=10^4$"),
        ("beta2_gm_1", TEAL, "o", "-", r"$\mathbb{C}$, $g_m=1$"),
        ("beta2_gm_1e4", TEAL, "s", "--", r"$\mathbb{C}$, $g_m=10^4$"),
    ]
    for key, col, mk, ls, lab in tcfg:
        pts = trajs[key]
        folds = [p for p in pts if not p["smooth"]]
        sm = next((p for p in pts if p["smooth"]), None)
        xs = [p["n"] for p in folds]
        ys = [p["fold_am"] for p in folds]
        if sm is not None:
            ax2.plot(xs + [sm["n"]], ys + [sm["pinch_am"]], color=col, lw=1.6, ls=ls, alpha=0.85, zorder=2)
            ax2.scatter([sm["n"]], [sm["pinch_am"]], color=col, marker="*", s=120, zorder=5, edgecolor="white", lw=0.5)
        else:
            ax2.plot(xs, ys, color=col, lw=1.6, ls=ls, alpha=0.85, zorder=2)
        ax2.scatter(xs, ys, color=col, marker=mk, s=26, zorder=4, label=f"{lab} ($n_{{\\mathrm{{cusp}}}}={sm['n']}$)" if sm else lab)
    ax2.axhline(0.20, color=MUTED, lw=0.85, ls=":")
    ax2.axhline(0.50, color=MUTED, lw=0.85, ls=":")
    ax2.text(23.7, 0.212, r"unital right fold ($g_m=1$)", fontsize=6.4, color=MUTED, ha="right")
    ax2.text(23.7, 0.512, r"unital right fold ($g_m\to\infty$)", fontsize=6.4, color=MUTED, ha="right")
    ax2.scatter([], [], color=SLATE, marker="*", s=95, label=r"first fold-free rank ($\star$)")
    ax2.set_xlim(6.5, 24.1)
    ax2.set_ylim(-0.02, 0.80)
    ax2.set_xlabel(r"Rank  $n$  in  $J_n(\mathbb{F}_\beta)_0$")
    ax2.set_ylabel(r"Left fold / pinch ratio  $\alpha / \alpha_{\mathrm{std}}$")
    ax2.set_title(r"B.  Left folds rise into cusp closure")
    ax2.legend(loc="lower right", fontsize=6.7, bbox_to_anchor=(0.99, 0.01))

    # Panel C: Pinch ratio at n_cusp vs g_m
    gx = np.geomspace(0.07, 1.8e4, 240)
    ax3.plot(gx, 3.0 * gx / (4.0 * gx + 6.0), color=INK, lw=1.9, label=r"$\frac{3g_m}{4g_m+6}$ (empirical ref.)", zorder=2)
    ax3.plot(gx, gx / (2.0 * gx + 3.0), color=SLATE, lw=1.35, ls="--", label=r"$\frac{g_m}{2g_m+3}$ (unital right fold)", zorder=2)
    c1 = cusps["beta1"]
    c2 = cusps["beta2"]
    ax3.scatter([r["gm"] for r in c1], [r["pinch_am"] for r in c1], color=BLUE, marker="o", s=40, zorder=4, label=r"$\mathbb{R}$ pinch at $n_{\mathrm{cusp}}$")
    ax3.scatter([r["gm"] for r in c2], [r["pinch_am"] for r in c2], color=TEAL, marker="s", s=34, zorder=5, facecolors="none", lw=1.4, label=r"$\mathbb{C}$ pinch at $n_{\mathrm{cusp}}$")
    ax3.axhline(0.75, color=MUTED, lw=0.8, ls=":")
    ax3.text(0.085, 0.766, "asymptote 3/4", fontsize=7.1, color=MUTED)
    ax3.set_xscale("log")
    ax3.set_xlim(0.07, 1.8e4)
    ax3.set_ylim(0.0, 0.84)
    ax3.set_xlabel(r"Scalar weight multiplier  $g_m = m(m-1)\gamma$")
    ax3.set_ylabel(r"Pinch ratio  $\alpha_{\mathrm{pinch}} / \alpha_{\mathrm{std}}$")
    ax3.set_title(r"C.  Pinch location across $g_m$ (5D slice)")
    ax3.legend(loc="lower right", fontsize=7.0)

    fig.tight_layout(w_pad=2.1)
    fig.savefig(FIGS / "05_conformal_cusp_and_traceless.png", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    setup_style()
    FIGS.mkdir(parents=True, exist_ok=True)
    fig1_jnw_stability()
    fig2_triang_mode_crossing()
    fig3_alpha_phase_diagram()
    fig4_bilinear_mlp()
    fig5_conformal_cusp()
    print("[OK] Wrote 5 PNG figures to", FIGS)


if __name__ == "__main__":
    main()
