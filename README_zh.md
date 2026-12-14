# 具有正下密度的连续大素数间隙链（Lean 4 无条件形式化）

> [English README](README.md) · [中文论文 PDF（14 页）](paper/prime_gap_chains_paper_zh.pdf) · [英文论文 PDF（18 页）](paper/prime_gap_chains_paper.pdf) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md)

本仓库包含**连续大素数间隙链**与**固定精度差分盒并集正下密度**定理的 **Lean 4.36.0 无条件形式化证明**（覆盖 $\kappa=4$ 基础版与 $\kappa=3.999$ 加强版，共 8 条顶层定理、147 个本地证明模块）、**18 页英文论文**、**14 页中文论文**以及**零 Mathlib 依赖离线内核回放工具**。

---

## 核心定理

记 $p_n$ 为第 $n$ 个素数（Lean 中 `Nat.nth Nat.Prime` 从 0 开始，$p_0 = 2$），记 $d_n = p_{n+1} - p_n$，调和数 $H_j = \sum_{i=1}^j 1/i$（$H_0 = 0$）。

1. **连续大素数间隙链（定理 1.1）：** 对任意固定正整数 $k \ge 1$ 以及实数 $C > 0, A > 1$，取显式上界 $D = 4(C+1)(4(A+1))^{8k^2} + 2$，存在 $c > 0$ 使对一切充分大的 $X$，至少有 $c X / \log X$ 个起点 $n$ 满足 $X < p_n < \cdots < p_{n+k} \le 2X$、每个间隙 $C < d_{n+j}/\log p_{n+j} < D$，且相邻间隙按倍率 $A$ 严格递增（$d_{n+j+1} > A d_{n+j}$）；反向严格递减链（$d_{n+j} > A d_{n+j+1}$）共用同一组 $D, c$ 独立成立。两者在素数下标集中均有正的下渐近密度。
2. **锐化有限差分盒并集正下密度（定理 1.2，$\kappa = 3.999$）：** 只要整数 $K$ 满足
   $$K \ge 4 \quad (k = 1), \qquad K > 7.998 k^2 - 2k H_{k-1} - 2 \quad (k \ge 2)$$
   （特别地，**单间隙仅需 $4$ 个节点**，**连续双间隙仅需 $26$ 个节点**），对任意非降实数节点表 $\beta_1 \le \cdots \le \beta_K$（允许重复）与任意固定容差 $\varepsilon > 0$，候选差分盒的 $\varepsilon$-邻域并在每个充分大二进区间 $(X, 2X]$ 中至少捕获 $c X / \log X$ 条连续素数链，并在素数下标集中具有正下密度。

### 与既有文献的对照

| 文献 | 研究对象 | 节点数要求 | 频率结论 |
|---|---|---|---|
| OpenAI (2026-09-25) | 单个大间隙（$k=1$） | — | 正下密度 |
| Ding–Li–Zhang (2026) | 双侧大间隙（$k=2$） | — | 正下密度 |
| Banks–Freiberg–Maynard (2016) | 连续 $k$ 个归一化间隙 | $8k^2 + 16k$ | 存在极限点 |
| Merikoski (2020) | 单个归一化间隙（$k=1$） | $4$ | 存在极限点 |
| **本仓库（Lean 4.36.0）** | **连续 $k$ 个归一化间隙** | **$4$ ($k=1$)，$26$ ($k=2$)，$> 7.998k^2 - 2kH_{k-1} - 2$** | **任意固定 $\varepsilon > 0$ 下正下密度** |

---

## 零自定义包装的八条顶层 Lean 声明

`PrimeGapChains` 命名空间下的全部 **8 条导出定理**均仅使用 Lean 4 / Mathlib 原生概念（`Nat.nth Nat.Prime`、`Real.log`、`harmonic`、`Monotone`、`StrictMono`、`Filter.atTop`、`Finset.range`）陈述，无需信任任何中间自定义谓词：

- 基础版（[`lean/src/PrimeGapChains.lean`](lean/src/PrimeGapChains.lean)）：`difference_boxes`、`difference_boxes_index_density`、`prime_gap_chains`、`prime_gap_chains_index_density`。
- 加强版（[`lean/plus/PrimeGapChainsSharp.lean`](lean/plus/PrimeGapChainsSharp.lean)）：`difference_boxes_sharp`、`difference_boxes_sharp_index_density`、`four_nodes`（4 节点单间隙）、`twenty_six_nodes`（26 节点双间隙）。
- 独立签名与精确有理数校验（[`lean/proofPlus/CheckTypes.lean`](lean/proofPlus/CheckTypes.lean)）：独立复核全部 8 条签名及陈氏系数精确值 `3905118634001 / 976560546875 < 3.998850`。

---

## 一行命令离线内核复验（无需 Mathlib / Lake）

从本仓库 **GitHub Release (`v1.0.0`)** 下载 115 MB 加强版离线内核包 `PrimeGapChains-Sharp-20261214-Kernel.zip`（覆盖全部 8 条定理，62,033 条导出记录），解压后在包目录用官方 **Lean 4.36.0** 与 Python 3 运行：

```bash
python replay.py --bin /path/to/lean-4.36.0/bin
```

预期退出码为 `0`，SHA-256 精确匹配 `f78b705d84a77b5062394cd9fb6808c27493e76117724f6887b4309dc7c14d33`，公理表严格为 `Classical.choice, Quot.sound, propext`，且 `leanchecker` 输出 `Lean default kernel accepts the solution`。详细防作弊审查清单见 [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md)。

---

## 诚实边界说明

1. **常数非有效性**：基础版与加强版均调用经典素数计数型 Bombieri–Vinogradov 定理（`bombieriVinogradov_piAP`，依赖 Siegel 定理），因此下密度常数 $c, \delta > 0$ 与充分大阈值 $X_0, N_0$ 为**非有效存在量**；`prime_gap_chains` 的间隙上界 $D = 4(C+1)(4(A+1))^{8k^2} + 2$ 是完全显式的。
2. **差分盒并集**：正下密度针对全部候选开差分盒的**并集**（每个起点 $n$ 可各自选取严格递增节点子列），不保证预先指定的单个盒具有正下密度。
3. **同行评议**：Lean 内核验证确保在标准三公理下的逻辑严密性，外部数学同行评审与优先权核查保持开放欢迎。

---

## AI 贡献声明与致谢

> 本研究采用人机协作的研究模式。核心数学证明的探索、推导、改进与 Lean 4 形式化主要由 AI 系统（GPT-6.3-Astra，经由 Dots 与 Codex）完成（*developed primarily by AI systems*）；**Gemini 4 Neon**（Antigravity）协助完成了顶层声明与公理独立审查、离线复验包与指南整理、英文定稿修订、中文论文编校及开源仓库构建。人类作者负责选题、研究方向引导、工作流编排、独立复验组织、学术规范审查与论文整理，并对最终发表成果承担责任。

特别致谢 Lean 4、Mathlib、[Goldbach 证明仓](https://github.com/CGandGameEngineLearner/goldbach-proofs) 及 **`lixiang90`** 的 [`AnalyticNumberTheory-Lean`](https://github.com/lixiang90/AnalyticNumberTheory-Lean)（提供了上游 `bombieriVinogradov_piAP` 与定量一维线性筛 `linearSieve_quantitative_bounds`）。
