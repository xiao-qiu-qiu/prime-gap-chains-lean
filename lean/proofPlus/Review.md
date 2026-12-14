# PrimeGapChains 加强版复验

Lean 4.36.0，κ = 3.999。原题来自 *Chains of large prime gaps with positive lower density*。人工提供题目、基线和验收要求，形式化及复验工具由 AI 系统协作编写。以下记录本地机检。

## 八个导出入口

`src/PrimeGapChains.lean` 保留 κ = 4 的 `difference_boxes`、`difference_boxes_index_density`、`prime_gap_chains` 和 `prime_gap_chains_index_density`。链定理同时给出严格倍率递增与递减两个方向，使用同一上界常数。`plus/PrimeGapChainsSharp.lean` 增加以下四条定理，均在 `PrimeGapChains` 命名空间。

| 名称 | 结论 |
| --- | --- |
| `difference_boxes_sharp` | $k=1$ 时 $K\ge4$，$k\ge2$ 时 $K>7.998k^2-2kH_{k-1}-2$。每个充分大的实数 $X$ 都有至少 $cX/\log X$ 个起点，整段落在 $(X,2X]$。 |
| `difference_boxes_sharp_index_density` | 前 $N$ 个素数下标中满足同一盒并条件的比例，对所有充分大的 $N$ 有固定正下界。 |
| `four_nodes` | 单间隙在四个节点产生的差分开区间并中。 |
| `twenty_six_nodes` | 连续两间隙由 26 个节点中同一组 $i<j<l$ 产生的两个差分逼近。 |

`Nat.nth Nat.Prime` 从下标 0 的素数 2 开始。每个间隙除以它的左端素数的自然对数。起点集合是互异下标的有限集。节点非降且可重复，陈述允许任意实节点，因而覆盖非负节点。精度先固定，起点可各选自己的节点子列。

## 本次机检

2026-12-14，`plus/AuditPlus.lean` 遍历 147 个本地证明模块的 1501 条定理声明。另在新对象目录从源码重编 76 个上游模块，再将本地证明合并编译，`CheckJoined.lean` 审计通过 1425 条定理声明。两份清单还原私有名字后，分模块独有的 98 条和合并稿独有的 22 条均为 Lean 自动生成的辅助声明。两次审计仅允许 `propext`、`Classical.choice`、`Quot.sound`。八条顶层签名均在两种构建下通过独立检查。

`joined/JoinedProof.lean` 的 SHA256 为 `dd658f23d46b7c55048cac4256676044f6a4b47a5199b172210cd4bb46bf28db`。合并稿第 2110 行有一条 `simp` 参数 `Nat.lt_succ_iff` 多余的提示，对应 `src/PoissonBox.lean` 第 54 行。编译和审计记录在 `logs/` 中。

八个目标及完整依赖由 `leanexport` 导出。交付的合并版 `export.jsonl` 含 62033 条定理记录，712227306 字节，SHA256 为 `f78b705d84a77b5062394cd9fb6808c27493e76117724f6887b4309dc7c14d33`。合并版及另行导出的分模块版均按下文的离线命令通过 Lean 默认内核，退出码 0。

## 证明与论文

基础版用经典 `bombieriVinogradov_piAP`。`Windows` 平移节点后取窗口宽度 $\varepsilon/(8(K+1))$，第 $i$ 个节点再右移两倍宽度乘 $i$，即使所有节点相等也能严格分离。W1 改用有限个光滑函数、导数支集互不相交及有限多重次数盒。`SlotLimit` 和 `DeletionMass` 计入匹配阶乘和有序双删重数。加强版继续使用这些估计。

1. C1 取 $D=X^{0.499999}$、$Y=X^{0.16129}$、$Z=X^{0.177419}$。固定权重后取 $w=(\log X)^C$。`PreSieve` 的有限容斥只留下截断层，普通除数、截断除数和筛模数的乘积指数至多 $0.0000005+0.00000025+0.499999=0.49999975$。`ShiftModel` 分开互素与共享素因子的情形。`ShiftComplete` 对线性筛实际需要的模数，用 $4^{\omega(d)}$ 加权控制余项，再由 `ShiftSample` 对全部移位求和。
2. `PairCalibration` 给出所需的单侧质量界。`SelbergFloor` 用二次型对角化和 Cauchy 不等式，`SelbergLimit` 用粗数调和和与 Mertens 第三定理，将短分母乘筛积控制在 $(0.1/0.16129)e^{-\gamma}+o(1)$。辅助光滑通道的支撑上界为 0.1，能量可任意逼近 10。这里采用单侧估计，论文中的预筛总质量渐近等式未作为独立结论形式化。
3. C2 对实权应用定量一维线性筛。`SiftRange` 和 `ChenProfileBand` 用 $w<p<Y$ 与 $Y\le p<Z$，对应论文的 $w<p\le Y$ 与 $Y<p\le Z$。点态不等式、互素性和素数和界均按 Lean 端点直接证明。第二个筛和的主项参数取 $A/\varphi(p)$，`ChenSumsResidual` 证明 $(p,d)\mapsto pd$ 在求和范围内单射。
4. C3 用 81 个矩形及可分离光滑通道构造二维筛权，面积总和为 0.02176819375，能量界为 46。`TripleCRT` 直接比较同余计数，`TripleBound` 得三素因子项的系数上界 $46(0.096)^3/6$。`ChenPair` 用有理运算检验合并系数严格小于 3.9989，`SharpTransfer` 将剩余误差吸收到 3.999。`proofPlus/CheckTypes.lean` 另行核对论文列出的精确值 $3905118634001/976560546875<3.998850$。

## 从源码复编

源码包包含 `src/`、`plus/`、`joined/`、上游源文件 `vendor/` 及独立检查工具。上游来自 H2 4.36 中迁移的 lixiang90 `AnalyticNumberTheory-Lean`，散列见 `joined/manifest.json`，许可见 `licenses/`。另备 Python 3.10 或更新版本、Lean 4.36.0 工具链和按 `lake-manifest.json` 构建好的依赖，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将 `LEAN_BIN` 和 `LAKE_PACKAGES` 换成工具链 `bin` 和锁定项目的 `.lake/packages` 目录。

```text
python -I -B proofPlus/clean_merge.py generated
python -I -B proofPlus/clean_merge.py clean --bin LEAN_BIN --packages LAKE_PACKAGES --compile --export
python -I -B proofPlus/clean_merge.py modular --bin LEAN_BIN --packages LAKE_PACKAGES --modules
```

每条命令用新输出目录。第一条生成合并稿、清单和审计。第二条从源码编译上游和合并稿，运行合并审计及 `proofPlus/CheckTypes.lean`，再导出并回放。第三条重编分模块源码，执行 `plus/AuditPlus.lean` 和独立类型检查。分模块审计读取两个源码目录，逐个检查全部本地定理声明的传递公理，漏掉任何证明模块都会失败。

## 离线内核复验

在解压后的内核包根目录运行下列命令。工具已在搜索路径上时可以省略 `--bin LEAN_BIN`。

```text
python -I -B replay.py --bin LEAN_BIN
```

`replay.py` 与 `kernel_common.py` 只使用 Python 标准库。脚本核对 `export.sha256`、导出版本、八个目标的证明记录和公理表，删除子进程环境中的 `LEAN_PATH`，在包目录调用 `leanchecker --from-export`。成功要求标准输出为 `Lean default kernel accepts the solution` 且退出码为 0。两包均有逐文件 `SHA256SUMS`。内核包附带的两份顶层源码供核对陈述。
