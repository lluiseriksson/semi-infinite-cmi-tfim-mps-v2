"""High-precision 1D TFIM Toeplitz-CTM benchmark & publication vector figures for ARR-2026-7X027P5YTZ9M88CK (v2).

Generates:
  - data/tfim_toeplitz_benchmark.json (50-digit thermodynamic-limit L=inf free-fermion TFIM CMI benchmark)
  - figures/fig1_parity_separation_and_mps.pdf (3-regime Bell-diagonal MPS parity separation + Pinsker/chi^2 sandwich)
  - figures/fig2_tfim_phase_and_estimators.pdf (1D TFIM full phase scan, dual-panel xi_local(w), and half-shifted Richardson)
"""
from __future__ import annotations

import json
import pathlib
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

mp.mp.dps = 50


def tfim_scut_exact(h_val: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    k = mp.mpf(1) / h_val
    kp = mp.sqrt(1 - k**2)
    eps = mp.pi * mp.ellipk(kp**2) / mp.ellipk(k**2)
    s = mp.mpf(0)
    for j in range(500):
        x = (2 * j + 1) * eps
        if x > 140:
            break
        s += x / (1 + mp.exp(x)) + mp.log(1 + mp.exp(-x))
    return s, eps


def tfim_gn_exact(h_val: mp.mpf, n_max: int) -> dict[int, mp.mpf]:
    k = mp.mpf(1) / h_val
    gs: dict[int, mp.mpf] = {}
    for n in range(-n_max, n_max + 1):
        if n >= 0:
            pref = (k**n) * mp.rf(mp.mpf("-0.5"), n) / mp.factorial(n)
            gs[n] = pref * mp.hyp2f1(n - mp.mpf("0.5"), mp.mpf("0.5"), n + 1, k**2)
        else:
            m = -n
            pref = (k**m) * mp.rf(mp.mpf("0.5"), m) / mp.factorial(m)
            gs[n] = pref * mp.hyp2f1(m + mp.mpf("0.5"), mp.mpf("-0.5"), m + 1, k**2)
    return gs


def tfim_sb_exact(gs: dict[int, mp.mpf], w_val: int) -> mp.mpf:
    T = mp.matrix(w_val, w_val)
    for r in range(w_val):
        for s in range(w_val):
            T[r, s] = gs[r - s]
    evals = mp.eigsy(T.T * T, eigvals_only=True)
    S = mp.mpf(0)
    for ev in evals:
        nu = mp.sqrt(max(mp.mpf(0), min(mp.mpf(1), ev)))
        p1 = (1 + nu) / 2
        p2 = (1 - nu) / 2
        if 0 < p1 < 1:
            S -= p1 * mp.log(p1) + p2 * mp.log(p2)
    return S


def ols_xi(iw: dict[int, mp.mpf], a: int, b: int) -> tuple[mp.mpf, mp.mpf]:
    xs = [mp.mpf(k) for k in range(a, b + 1)]
    ys = [mp.log(iw[k]) for k in range(a, b + 1)]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    alpha = -slope
    return alpha, 1 / alpha


def bell_cmi(le: mp.mpf, lp: mp.mpf, lm: mp.mpf, w: int) -> mp.mpf:
    mus = [
        (1 + le**w + lp**w + lm**w) / 4,
        (1 + le**w - lp**w - lm**w) / 4,
        (1 - le**w + lp**w - lm**w) / 4,
        (1 - le**w - lp**w + lm**w) / 4,
    ]
    val = mp.mpf(0)
    for m in mus:
        if m > 0:
            val += m * mp.log(4 * m)
    return val


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent.parent
    data_dir = root / "data"
    fig_dir = root / "figures"
    data_dir.mkdir(parents=True, exist_ok=True)
    fig_dir.mkdir(parents=True, exist_ok=True)

    # 1. Compute full thermodynamic-limit 1D TFIM phase scan
    h_list = ["3.0", "2.0", "1.5", "1.2", "1.05", "1.005"]
    bench = {"precision_dps": 50, "phase_scan": {}, "large_w_asymptotics": {}, "v1_reconciliation": {}}
    tfim_curves: dict[str, dict[int, mp.mpf]] = {}

    for h_str in h_list:
        h = mp.mpf(h_str)
        w_max = 30 if h_str in ("1.5", "1.005") else 16
        scut, eps = tfim_scut_exact(h)
        gs = tfim_gn_exact(h, w_max + 2)
        iw = {w: 2 * scut - tfim_sb_exact(gs, w) for w in range(1, w_max + 1)}
        tfim_curves[h_str] = iw
        rs = {w: mp.log(iw[w] / iw[w + 1]) for w in range(1, w_max)}
        xi_locs = {w: 1 / rs[w] for w in range(1, w_max)}
        r_safe = {w: (w + mp.mpf("1.5")) * rs[w + 1] - (w + mp.mpf("0.5")) * rs[w] for w in range(1, w_max - 1)}

        a611, xi611 = ols_xi(iw, 6, 11)
        a612, xi612 = ols_xi(iw, 6, 12)
        a712, xi712 = ols_xi(iw, 7, 12)
        r_exact = 2 * mp.log(h)
        xi_z = 1 / mp.log(h)
        xi_cmi = 1 / r_exact

        bench["phase_scan"][h_str] = {
            "S_cut": mp.nstr(scut, 12),
            "xi_z_exact": mp.nstr(xi_z, 10),
            "xi_even_exact": mp.nstr(xi_cmi, 10),
            "alpha_exact_2lnh": mp.nstr(r_exact, 10),
            "I_w1": mp.nstr(iw[1], 10),
            "I_w6": mp.nstr(iw[6], 10),
            "I_w12": mp.nstr(iw[12], 10),
            "xi_OLS_6_11": mp.nstr(xi611, 8),
            "xi_OLS_6_12": mp.nstr(xi612, 8),
            "xi_OLS_7_12": mp.nstr(xi712, 8),
            "alpha_OLS_6_11": mp.nstr(a611, 8),
            "xi_local_w1": mp.nstr(xi_locs[1], 8),
            "xi_local_w11": mp.nstr(xi_locs[11], 8),
            "r_local_w11": mp.nstr(rs[11], 8),
            "r_safe_w11": mp.nstr(r_safe[11], 8),
            "rel_err_OLS_pct": mp.nstr(100 * abs(a611 - r_exact) / r_exact, 5),
            "rel_err_rsafe_w11_pct": mp.nstr(100 * abs(r_safe[11] - r_exact) / r_exact, 5),
        }
        if h_str in ("1.5", "1.005"):
            bench["phase_scan"][h_str]["I_table_1_to_12"] = {str(w): mp.nstr(iw[w], 12) for w in range(1, 13)}
            bench["phase_scan"][h_str]["xi_local_table_1_to_11"] = {str(w): mp.nstr(xi_locs[w], 8) for w in range(1, 12)}
            bench["phase_scan"][h_str]["xi_local_w25"] = mp.nstr(xi_locs[25], 8)
            bench["phase_scan"][h_str]["xi_local_w29"] = mp.nstr(xi_locs[29], 8)

    # Record v1 reconciliation explicitly
    bench["v1_reconciliation"] = {
        "h1p5": {
            "v1_xi_corr_TeNPy": "1.120",
            "exact_xi_z": bench["phase_scan"]["1.5"]["xi_z_exact"],
            "exact_xi_even_and_CMI": bench["phase_scan"]["1.5"]["xi_even_exact"],
            "v1_xi_rec_early_6_11": "1.149",
            "exact_Linf_xi_OLS_6_11": bench["phase_scan"]["1.5"]["xi_OLS_6_11"],
            "v1_sensitivity": "[1.149, 1.158]",
            "exact_Linf_sensitivity": f"[{float(mp.mpf(bench['phase_scan']['1.5']['xi_OLS_6_11'])):.3f}, {float(mp.mpf(bench['phase_scan']['1.5']['xi_OLS_7_12'])):.3f}]",
        },
        "h1p005": {
            "v1_xi_corr_TeNPy": "87.774",
            "exact_xi_z": bench["phase_scan"]["1.005"]["xi_z_exact"],
            "exact_xi_even_and_CMI": bench["phase_scan"]["1.005"]["xi_even_exact"],
            "v1_xi_rec_early_6_11": "20.485",
            "exact_Linf_xi_OLS_6_11": bench["phase_scan"]["1.005"]["xi_OLS_6_11"],
            "v1_sensitivity": "[20.485, 22.017]",
            "exact_Linf_sensitivity": f"[{float(mp.mpf(bench['phase_scan']['1.005']['xi_OLS_6_11'])):.3f}, {float(mp.mpf(bench['phase_scan']['1.005']['xi_OLS_7_12'])):.3f}]",
        },
    }

    (data_dir / "tfim_toeplitz_benchmark.json").write_text(json.dumps(bench, indent=2) + "\n", encoding="utf-8")

    # Styling
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.grid": True,
        "grid.alpha": 0.25,
    })

    # === FIGURE 1: Bell-diagonal chi=2 MPS 3-regime parity separation & quadratic sandwich ===
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.0), constrained_layout=True)
    ws = list(range(1, 17))
    reg_specs = [
        ("Regime A (odd-dom): $\\lambda_+=41/49,\\ \\lambda_e=31/49$", mp.mpf(31)/49, mp.mpf(41)/49, mp.mpf(23)/49, "#1f4e79", "o"),
        ("Regime B (TFIM coinc.): $\\lambda_+=7/9,\\ \\lambda_e=49/81$", mp.mpf(49)/81, mp.mpf(7)/9, mp.mpf(31)/81, "#b45309", "s"),
        ("Regime C (even-dom): $\\lambda_e=7/9,\\ \\lambda_+=1/9$", mp.mpf(7)/9, mp.mpf(1)/9, -mp.mpf(1)/9, "#166534", "^"),
    ]
    for label, le, lp, lm, col, mk in reg_specs:
        cmi_vals = [float(bell_cmi(le, lp, lm, w)) for w in ws]
        lmax = max(abs(le), abs(lp), abs(lm))
        lo_vals = [float(mp.mpf("0.5") * (lmax ** (2 * w))) for w in ws]
        hi_vals = [float(le ** (2 * w) + lp ** (2 * w) + lm ** (2 * w)) for w in ws]
        ax1.semilogy(ws, cmi_vals, color=col, marker=mk, markersize=4.2, lw=1.6, label=label)
        ax1.fill_between(ws, lo_vals, hi_vals, color=col, alpha=0.11)
    ax1.set_xlabel("Collar width $w$")
    ax1.set_ylabel(r"Semi-infinite CMI $I(A:C\mid B(w))$")
    ax1.set_title("(a) Exact Bell-Diagonal MPS CMI & Pinsker--$\\chi^2$ Sandwich")
    ax1.legend(loc="lower left", framealpha=0.92)
    ax1.set_xlim(1, 16)

    # Panel (b): Bar/scatter comparison of xi_full, xi_even, xi_CMI across 4 exact models!
    models = ["Regime A\n(Odd-dom)", "Regime B\n(TFIM coinc.)", "Regime C\n(Even-dom)", "Zero-Even\n$(4/5,3/5)$"]
    xi_full_list = [
        float(-1 / mp.log(mp.mpf(41)/49)),
        float(-1 / mp.log(mp.mpf(7)/9)),
        float(-1 / mp.log(mp.mpf(7)/9)),
        float(-1 / mp.log(mp.mpf(24)/25)),
    ]
    xi_even_list = [
        float(-1 / mp.log(mp.mpf(31)/49)),
        float(-1 / mp.log(mp.mpf(49)/81)),
        float(-1 / mp.log(mp.mpf(7)/9)),
        0.0,
    ]
    xi_cmi_list = [x / 2.0 for x in xi_full_list]
    x_pos = [0, 1, 2, 3]
    bw = 0.25
    ax2.bar([p - bw for p in x_pos], xi_full_list, width=bw, color="#334155", label=r"$\xi_{\mathrm{full}}$")
    ax2.bar(x_pos, xi_cmi_list, width=bw, color="#2563eb", label=r"$\xi_{\mathrm{CMI}} = \xi_{\mathrm{full}}/2$")
    ax2.bar([p + bw for p in x_pos], xi_even_list, width=bw, color="#dc2626", label=r"$\xi_{\mathrm{even}}$")
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels(models, fontsize=8.5)
    ax2.set_ylabel("Decay length scale (lattice sites)")
    ax2.set_title(r"(b) Three-Regime Separation of $\xi_{\mathrm{full}}$, $\xi_{\mathrm{CMI}}$, and $\xi_{\mathrm{even}}$")
    ax2.set_yscale("log")
    ax2.set_ylim(0.5, 40)
    ax2.annotate(r"$\xi_{\mathrm{even}}=0$", xy=(3 + bw, 0.55), xytext=(2.65, 1.3),
                 arrowprops=dict(arrowstyle="->", color="#dc2626", lw=1.0), fontsize=8.0, color="#dc2626")
    ax2.legend(loc="upper left", framealpha=0.92)
    fig.savefig(fig_dir / "fig1_parity_separation_and_mps.pdf", bbox_inches="tight")
    plt.close(fig)

    # === FIGURE 2: 1D TFIM Thermodynamic-Limit Phase Scan, Split-Axis xi_local(w), & Richardson ===
    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(12.2, 3.8), constrained_layout=True)

    # Panel (a): I(w) across full phase scan
    colors = {"3.0": "#0f766e", "2.0": "#1d4ed8", "1.5": "#7c3aed", "1.2": "#c2410c", "1.05": "#be123c", "1.005": "#111827"}
    for h_str in h_list:
        iw = tfim_curves[h_str]
        w_vals = sorted(w for w in iw.keys() if w <= 16)
        ax1.semilogy(w_vals, [float(iw[w]) for w in w_vals], marker="o", markersize=3.0, lw=1.5,
                     color=colors[h_str], label=f"$h={h_str}$")
    ax1.set_xlabel("Collar width $w$")
    ax1.set_ylabel(r"$I_{\mathrm{TFIM}}(A:C\mid B(w))$ ($L=\infty$)")
    ax1.set_title(r"(a) Exact $L=\infty$ TFIM CMI Scan")
    ax1.legend(loc="lower left", ncol=2, fontsize=7.5, framealpha=0.92)
    ax1.set_xlim(1, 16)

    # Panel (b): Gapped h = 1.5 dedicated y-axis (fixes v1's flattened shared axis!)
    iw15 = tfim_curves["1.5"]
    w15 = list(range(1, 28))
    r15 = [float(mp.log(iw15[w] / iw15[w + 1])) for w in w15]
    xiloc15 = [1.0 / r for r in r15]
    rsafe15 = [float((w + mp.mpf("1.5")) * mp.log(iw15[w + 1] / iw15[w + 2]) - (w + mp.mpf("0.5")) * mp.log(iw15[w] / iw15[w + 1])) for w in range(1, 27)]
    xisafe15 = [1.0 / r for r in rsafe15]
    xi_ex15 = float(1 / (2 * mp.log(mp.mpf("1.5"))))
    ax2.plot(w15, xiloc15, "o-", color="#7c3aed", markersize=3.2, lw=1.5, label=r"Naive $\xi_{\mathrm{local}}(w)$")
    ax2.plot(list(range(1, 27)), xisafe15, "s-", color="#059669", markersize=3.0, lw=1.4, label=r"Half-shifted Rich. $\alpha_{\mathrm{safe}}(w)^{-1}$")
    ax2.axhline(xi_ex15, color="#111827", ls="--", lw=1.2, label=r"Exact $\xi_{\mathrm{CMI}}=(2\ln 1.5)^{-1}=1.233$")
    ax2.axhline(1.120, color="#dc2626", ls=":", lw=1.2, label=r"v1 TeNPy $\xi_{\mathrm{corr}}=1.120$")
    ax2.set_xlabel("Collar width $w$")
    ax2.set_ylabel("Effective length (sites)")
    ax2.set_title(r"(b) Gapped $h=1.5$: Drift vs. Richardson")
    ax2.set_ylim(0.82, 1.36)
    ax2.set_xlim(1, 27)
    ax2.legend(loc="lower right", fontsize=7.3, framealpha=0.92)

    # Panel (c): Near-critical h = 1.005 dedicated y-axis (w = 1..29)
    iw005 = tfim_curves["1.005"]
    w005 = list(range(1, 30))
    xiloc005 = [float(1 / mp.log(iw005[w] / iw005[w + 1])) for w in w005]
    ax3.plot(w005, xiloc005, "o-", color="#111827", markersize=3.2, lw=1.6, label=r"Exact $L=\infty$ $\xi_{\mathrm{local}}(w)$")
    ax3.axhline(100.25, color="#2563eb", ls="--", lw=1.2, label=r"Exact $\xi_{\mathrm{CMI}}=\xi_{\mathrm{even}}=100.25$")
    ax3.axhline(87.774, color="#dc2626", ls=":", lw=1.2, label=r"v1 TeNPy $\xi_{\mathrm{corr}}=87.774$")
    ax3.axvspan(6, 11, color="#f59e0b", alpha=0.16, label="v1 fit window $[6,11]$")
    ax3.set_xlabel("Collar width $w$")
    ax3.set_ylabel("Effective length (sites)")
    ax3.set_title(r"(c) Near-Critical $h=1.005$ ($w \ll \xi_{\mathrm{CMI}}$)")
    ax3.set_ylim(0, 110)
    ax3.set_xlim(1, 29)
    ax3.legend(loc="center right", fontsize=7.3, framealpha=0.92)

    fig.savefig(fig_dir / "fig2_tfim_phase_and_estimators.pdf", bbox_inches="tight")
    plt.close(fig)
    print("GENERATED data/tfim_toeplitz_benchmark.json AND 2 VECTOR PDF FIGURES.")


if __name__ == "__main__":
    main()
