# Chains of Large Prime Gaps with Positive Lower Density (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (18 pages)](paper/prime_gap_chains_paper.pdf) · [中文论文 PDF (14 pages)](paper/prime_gap_chains_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional **Lean 4.36.0** formalization and self-contained manuscript proving that for every fixed length $k \ge 1$, large consecutive prime gap chains (with prescribed monotone growth or decay factors) and fixed-precision finite-difference boxes occur with **positive lower density** in every sufficiently large dyadic interval $(X, 2X]$ and in the prime indices.

---

## Main Results

Let $p_n$ denote the $n$-th prime (0-indexed in Lean via `Nat.nth Nat.Prime`, so $p_0 = 2$), let $d_n = p_{n+1} - p_n$, and write $H_j = \sum_{i=1}^j 1/i$ ($H_0 = 0$).

1. **Consecutive Large Prime Gap Chains (Theorem 1.1):** For every fixed integer $k \ge 1$ and reals $C > 0$, $A > 1$, setting the explicit upper bound $D = 4(C+1)(4(A+1))^{8k^2} + 2$, there exists $c > 0$ such that for all sufficiently large $X$, at least $c X / \log X$ starting indices $n$ satisfy $X < p_n < \cdots < p_{n+k} \le 2X$,
   $$C < \frac{d_{n+j}}{\log p_{n+j}} < D \quad (0 \le j < k), \qquad d_{n+j+1} > A d_{n+j} \quad (0 \le j < k-1),$$
   and likewise separately for the reversed inequalities $d_{n+j} > A d_{n+j+1}$ (with the same $D$ and $c$). Both directions also hold on sets of positive lower asymptotic density in the prime indices.
2. **Sharp Fixed-Precision Finite Difference Boxes (Theorem 1.2, $\kappa = 3.999$):** For any integer $k \ge 1$ and any $K$ satisfying
   $$K \ge 4 \quad (k = 1), \qquad K > 7.998 k^2 - 2k H_{k-1} - 2 \quad (k \ge 2)$$
   (in particular **$K = 4$** for a single gap and **$K = 26$** for two consecutive gaps), any nondecreasing real list $\beta_1 \le \cdots \le \beta_K$ (repetitions allowed), and any fixed $\varepsilon > 0$, the union of the $\varepsilon$-boxes around the $k$-step difference vectors $(\beta_{i_1}-\beta_{i_0}, \ldots, \beta_{i_k}-\beta_{i_{k-1}})$ ($i_0 < \cdots < i_k$) captures at least $c X / \log X$ consecutive prime chains in $(X, 2X]$ for all sufficiently large $X$, and has positive lower asymptotic density in the prime indices.

### Comparison with Prior Literature

| Reference | Target | Node threshold | Frequency |
|---|---|---|---|
| OpenAI (2026-09-25) | Single large gap ($k = 1$) | — | Positive lower density |
| Ding–Li–Zhang (2026) | Both-sided large gap ($k = 2$) | — | Positive lower density |
| Banks–Freiberg–Maynard (2016) | $k$ consecutive normalized gaps | $8k^2 + 16k$ | Limit point |
| Merikoski (2020) | Single normalized gap ($k = 1$) | $4$ | Limit point |
| **This repository (Lean 4.36.0)** | **$k$ consecutive normalized gaps** | **$4$ ($k=1$), $26$ ($k=2$), $> 7.998k^2 - 2kH_{k-1} - 2$** | **Positive lower density at fixed $\varepsilon > 0$** |

---

## Formal Statements (Zero Custom Wrapper Definitions)

All **8 exported top-level theorems** in the namespace `PrimeGapChains` are stated directly using standard Lean 4 and Mathlib primitives (`Nat.nth Nat.Prime`, `Real.log`, `harmonic`, `Monotone`, `StrictMono`, `Filter.atTop`, `Finset.range`):

| Theorem | Source file | Content |
|---|---|---|
| `PrimeGapChains.difference_boxes` | [`lean/src/PrimeGapChains.lean`](lean/src/PrimeGapChains.lean) | Basic difference-box union ($\kappa = 4$: $K \ge 5$ or $K > 8k^2 - 2kH_{k-1} - 2$) |
| `PrimeGapChains.difference_boxes_index_density` | [`lean/src/PrimeGapChains.lean`](lean/src/PrimeGapChains.lean) | Prime-index lower density ($\kappa = 4$) |
| `PrimeGapChains.prime_gap_chains` | [`lean/src/PrimeGapChains.lean`](lean/src/PrimeGapChains.lean) | Rising & falling gap chains with shared explicit $D$ and $c$ |
| `PrimeGapChains.prime_gap_chains_index_density` | [`lean/src/PrimeGapChains.lean`](lean/src/PrimeGapChains.lean) | Prime-index lower density for gap chains |
| `PrimeGapChains.difference_boxes_sharp` | [`lean/plus/PrimeGapChainsSharp.lean`](lean/plus/PrimeGapChainsSharp.lean) | Sharp difference-box union ($\kappa = 3.999$: $K \ge 4$ or $K > 7.998k^2 - 2kH_{k-1} - 2$) |
| `PrimeGapChains.difference_boxes_sharp_index_density` | [`lean/plus/PrimeGapChainsSharp.lean`](lean/plus/PrimeGapChainsSharp.lean) | Sharp prime-index lower density |
| `PrimeGapChains.four_nodes` | [`lean/plus/PrimeGapChainsSharp.lean`](lean/plus/PrimeGapChainsSharp.lean) | Single gap, $4$ nodes |
| `PrimeGapChains.twenty_six_nodes` | [`lean/plus/PrimeGapChainsSharp.lean`](lean/plus/PrimeGapChainsSharp.lean) | Two consecutive gaps, $26$ nodes |

For example, `PrimeGapChains.four_nodes` and `PrimeGapChains.twenty_six_nodes` in [`lean/plus/PrimeGapChainsSharp.lean`](lean/plus/PrimeGapChainsSharp.lean):

```lean
theorem four_nodes (β : Fin 4 → ℝ) (hβ : Monotone β) (ε : ℝ) (hε : 0 < ε) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
      c * X / log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+1) ≤ 2 * X) ∧
        ∃ i j : Fin 4, i < j ∧
          |(p (n+1) - p n) / log (p n) - (β j - β i)| < ε
```

All 8 signatures (plus the exact rational Chen bound `3905118634001 / 976560546875 < 3.998850`) are independently re-checked in [`lean/proofPlus/CheckTypes.lean`](lean/proofPlus/CheckTypes.lean).

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download **`PrimeGapChains-Sharp-20261214-Kernel.zip`** (115 MB, covering **all 8 theorems**) from the **GitHub Release (`v1.0.0`)** assets, unzip it to a clean directory, and run with official **Lean 4.36.0** and Python 3:

```bash
python replay.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA256 f78b705d84a77b5062394cd9fb6808c27493e76117724f6887b4309dc7c14d33`
- `712227306 bytes, 62033 theorem entries`
- `Targets PrimeGapChains.difference_boxes, PrimeGapChains.difference_boxes_index_density, PrimeGapChains.prime_gap_chains, PrimeGapChains.prime_gap_chains_index_density, PrimeGapChains.difference_boxes_sharp, PrimeGapChains.difference_boxes_sharp_index_density, PrimeGapChains.four_nodes, PrimeGapChains.twenty_six_nodes`
- `Axioms Classical.choice, Quot.sound, propext`
- `Lean default kernel accepts the solution`
- `leanchecker exit 0`

A standalone basic-edition kernel bundle (`PrimeGapChains-Basic-20261214-Kernel.zip`, 109 MB, 4 targets, $\kappa = 4$) and full source rebuild bundle (`PrimeGapChains-Sharp-20261214-Source.zip`, 1.3 MB, including all 76 vendored upstream files) are also attached to Release `v1.0.0`. See [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md) for full independent audit instructions.

---

## Verification Summary

- **Sharp corpus**: 147 local proof modules (`src/` + `plus/`), 1,501 local theorem declarations, 76 upstream modules rebuilt cleanly from source; zero `sorry`, zero `admit`, zero custom axioms.
- **Basic corpus**: 89 local proof modules, 1,075 local theorem declarations, 42 upstream modules rebuilt cleanly from source.
- **Transitive axioms**: Strictly `propext`, `Classical.choice`, and `Quot.sound`.
- **Empty-environment kernel replay**: Both modular and merged exports pass `leanchecker --from-export` with `LEAN_PATH` unset (`exit 0`).

---

## Scope and Honest Boundaries

1. **Non-effective density constants**: Both editions rely on the classical prime-counting Bombieri–Vinogradov theorem (`bombieriVinogradov_piAP`), which depends on Siegel's theorem. Accordingly, the lower-density constants $c, \delta > 0$ and the largeness thresholds for $X, N$ are **non-effective**. The upper-gap constant $D = 4(C+1)(4(A+1))^{8k^2} + 2$ in `prime_gap_chains` is explicit.
2. **Union of boxes (not a single prescribed box)**: Positive lower density holds for the *union* of candidate $\varepsilon$-boxes; different starting indices $n$ may choose different subsequences $f : \operatorname{Fin}(k+1) \to \operatorname{Fin} K$.
3. **Peer review**: Lean kernel verification guarantees logical validity from the three standard axioms; external mathematical peer review and priority checks remain open and welcome.

---

## AI Contribution Statement & Acknowledgements

> This work was conducted through human–AI collaboration. The core mathematical proof, including its exploration, derivation, refinement, and formalization in Lean 4, was developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex). **Gemini 4 Neon** (via Antigravity) assisted with independent top-level statement/axiom auditing, verification-kit packaging, manuscript editing, the Chinese edition, and repository organization. The human author was responsible for problem selection, research direction, workflow orchestration, coordination of independent verification, academic integrity review, and manuscript preparation, and assumes responsibility for the published results.

**Upstream & Community Acknowledgements:**
- **Lean 4.36.0** and **Mathlib** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **[Goldbach proof repository](https://github.com/CGandGameEngineLearner/goldbach-proofs)** (commit `db8f5430ed530c5e27ef5c3cd4e66cd443203cff`) and **`lixiang90`**'s [`AnalyticNumberTheory-Lean`](https://github.com/lixiang90/AnalyticNumberTheory-Lean), which provided the upstream `bombieriVinogradov_piAP` and `linearSieve_quantitative_bounds` modules.
