# PrimeGapChains 独立复验指南（AI Agent / 人工通用）

> **给人类朋友的懒人用法**：把本压缩包解压后，直接让你的 AI Agent（Codex / Claude Code / Antigravity / Cursor 等）读取本目录，然后复制下面这段发给它：
>
> ```text
> 请严格按照本目录下的 AGENT_VERIFY_GUIDE.md，对这份「连续大素数间隙链（PrimeGapChains）」的 Lean 4.36.0 证明做一次彻底的独立复验：
> 1. 校验文件 SHA-256 并解压离线内核包 PrimeGapChains-Sharp-20261214-Kernel.zip；
> 2. 用官方 Lean 4.36.0 的 leanchecker 在清空 LEAN_PATH 的环境下独立回放全部 62,033 条导出定理（覆盖全部 8 条顶层定理）；
> 3. 逐行审查顶层 PrimeGapChains.lean、PrimeGapChainsSharp.lean、CheckTypes.lean 及 replay.py/kernel_common.py，确认没有偷换概念、没有 sorry、没有自定义公理，并抽查导出文件里的目标类型与源码一致；
> 4. （可选）解压源码包扫一遍全部本地与上游源码的 sorry/axiom/native_decide，顺手看看本机能否复编英文论文；
> 5. 最后按指南末尾的模板给我输出一份客观、挑剔的独立核验报告。
> ```

---

## 给 AI Agent 的执行规范

你的任务是扮演**极度挑剔的独立第三方审稿人**，独立核验这份宣称在 **Lean 4.36.0** 中无条件证明了：
- 连续 $k$ 个大素数间隙递增/递减链的正下密度（`prime_gap_chains` 等）；
- $\kappa = 3.999$ 锐化版固定精度有限差分盒并集正下密度（`difference_boxes_sharp`，含 **4 节点单间隙 `four_nodes`** 与 **26 节点双间隙 `twenty_six_nodes`**，一般 $K > 7.998k^2 - 2kH_{k-1} - 2$）；

的形式化证明。**不要轻信任何现成日志，必须亲手跑命令并亲眼审查顶层源码。**

整个离线内核核验只需 **Python 3** 和 **Lean 4.36.0**，**不需要**下载 Mathlib 或 Lake 缓存。

---

### 阶段 1：校验文件完整性并解压离线内核包

1. 对照目录中的 `SHA256SUMS.txt` 校验 `PrimeGapChains-Sharp-20261214-Kernel.zip` 的 SHA-256：
   - 预期值：`df13f37873a3e9ff1309c12f8665a4a6b38aa740b3ec5bfeef97239979193a0b`
2. 解压到新建干净子目录 `kernel_verify/`（解压出的 `export.jsonl` 约 **712 MB**，请确保至少有 2 GB 磁盘空间）：
   - **Windows PowerShell**：
     ```powershell
     Expand-Archive -Path .\PrimeGapChains-Sharp-20261214-Kernel.zip -DestinationPath .\kernel_verify -Force
     ```
   - **macOS / Linux**：
     ```bash
     unzip -o PrimeGapChains-Sharp-20261214-Kernel.zip -d kernel_verify
     ```

---

### 阶段 2：准备官方 Lean 4.36.0 工具链（仅需 `leanchecker`）

导出文件 `export.jsonl` 使用 **Lean 4.36.0（export format 3.1.0）**，必须使用同版本 `leanchecker` 回放：
1. 若已安装 Lean 4.36.0，检查 `lean --version` 与 `leanchecker --help`。
2. 若装有 `elan`：
   ```bash
   elan toolchain install leanprover/lean4:v4.36.0
   ```
   工具链 `bin` 目录通常在 `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin`。
3. 若无 `elan`，直接从官方页面下载对应平台压缩包解压：
   `https://github.com/leanprover/lean4/releases/tag/v4.36.0`

---

### 阶段 3：审计 `replay.py` / `kernel_common.py` 并运行空环境内核回放

1. **先通读 `kernel_verify/replay.py` 与 `kernel_verify/kernel_common.py`**（纯 Python 标准库，无第三方依赖），确认：
   - 严格校验 `export.jsonl` 逐字节 SHA-256 与 `export.sha256` 一致；
   - 遍历导出流全部 `axiom` 与 `thm` 记录，严格限制公理集合恰为 `propext`、`Classical.choice`、`Quot.sound` 且无 `isUnsafe` 公理；
   - 确认全部 8 条目标定理都有证明项（`"value" in entry`）且无宇宙多态漏洞；
   - 清除 `LEAN_PATH` 环境变量后以 `LEAN_NUM_THREADS=1` 调用 `leanchecker --from-export export.jsonl`，并严格校验退出码 `0` 与标准输出。
2. **执行离线内核回放**（预计耗时数分钟，内存约 4–8 GiB）：
   ```bash
   cd kernel_verify
   python -I -B replay.py --bin <LEAN_436_BIN>
   ```
   （如果 `leanchecker` 已在 `PATH` 中，可省略 `--bin <LEAN_436_BIN>`。）
3. **必须亲自确认的通过标准**：
   - 退出码 **`0`**；
   - `SHA256 f78b705d84a77b5062394cd9fb6808c27493e76117724f6887b4309dc7c14d33`；
   - `712227306 bytes, 62033 theorem entries`；
   - `Targets` 包含全部 8 条目标定理；
   - `Axioms Classical.choice, Quot.sound, propext`；
   - `Lean default kernel accepts the solution` 与 `leanchecker exit 0`。

---

### 阶段 4：最核心的“防偷换概念”审查（不可跳过！）

`leanchecker` 保证推导无逻辑漏洞，但你必须**亲眼检查顶层定理陈述是不是真正的素数间隙链与差分盒定理**！请逐行阅读 `PrimeGapChains.lean`、`PrimeGapChainsSharp.lean` 和 `CheckTypes.lean`，核死下面 **6 条清单**：

1. **零自定义包装谓词**：确认全部 8 条定理直接用 Mathlib 原生 `Nat.nth Nat.Prime`（0 起始，$p_0=2$）、`Real.log`、`harmonic`、`Monotone`、`StrictMono`、`Filter.atTop`、`Finset.range` 陈述。
2. **真连续素数与全段边界**：确认每条定理要求的是连续下标 $p_n, p_{n+1}, \dots, p_{n+k}$（不是跳着取的素数），且全段满足 $X < p_n \land p_{n+k} \le 2X$（以及 `s : Finset ℕ` 保证起点下标互异，无重复计数）。
3. **归一化分母与倍率方向**：确认 `difference_boxes(_sharp)`、`four_nodes`、`twenty_six_nodes` 中每个间隙除以左端素数的自然对数 $\log(p_{n+j})$；`prime_gap_chains` 同时覆盖递增（`rising = true`：$A d_{n+j} < d_{n+j+1}$）与递减（`rising = false`：$A d_{n+j+1} < d_{n+j}$），且两方向共用显式 $D = 4(C+1)(4(A+1))^{8k^2}+2$ 和 $c > 0$。
4. **锐化门槛与节点数精确核对**：确认 `difference_boxes_sharp` 的前提确为 `(k = 1 ∧ 4 ≤ K) ∨ (2 ≤ k ∧ 7.998 * k^2 - 2 * k * harmonic (k-1) - 2 < K)`，`four_nodes` 确为 `Fin 4` 且 `i < j`，`twenty_six_nodes` 确为 `Fin 26` 且 `i < j ∧ j < l`（同一组节点三元组同时逼近相邻两间隙）。
5. **诚实范围核对**：确认并注明——正下密度针对候选差分盒的**并集**（`∃ f : Fin (k+1) → Fin K, StrictMono f` 在 `∀ n ∈ s` 内部，即不同起点可选不同节点子列）；且因为上游使用经典 Bombieri–Vinogradov 定理，常数 $c, \delta$ 与充分大阈值是非显式/非有效的（而 $D$ 是显式的）。
6. **导出文件与源码一致性核对**：抽查 `kernel_verify/export.jsonl` 中 8 条目标定理对应的类型记录，确认它们确实引用 `Nat.nth`、`Nat.Prime`、`Real.log` 且未被替换成弱命题。

---

### 阶段 5（可选）：源码静态扫描与论文编译

- 解压 `PrimeGapChains-Sharp-20261214-Source.zip`，扫描全部 `src/`、`plus/` 与 `vendor/` 的 `.lean` 文件，确认除上游注释普通英文单词外无任何 `sorry`、`admit`、`axiom`、`native_decide`、`unsafe`、`@[implemented_by]`、`@[extern]`。
- 若本机装有 `pdflatex`，可运行 `pdflatex -no-shell-escape prime_gap_chains_paper.tex`（三轮）自行复编英文论文 PDF。

---

## 建议 Agent 输出的独立核验报告模板

1. **验证结论**（通过 / 存疑 / 失败，一句话定性）
2. **运行环境**（操作系统、CPU、Lean 精确版本、Python 版本、内核回放耗时）
3. **离线内核回放实测结果**（实测 SHA-256、字节数、定理数、公理表、`leanchecker` 原样输出与退出码）
4. **防作弊 6 项审查结果**（逐项打钩并引用文件与行号）
5. **论文与边界核对**（确认论文声明、源码陈述与实测结果一致，特别核对非有效常数与盒并集边界）
