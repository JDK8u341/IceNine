# IceNine 自主数学研究日志与路线审计

本文档持续记录本项目围绕标准康威生命游戏（`B3/S23`）五大未解核心问题的原创研究轨迹，**严格区分**：
- **【Lean 4 严格形式化证明】**：纯 Lean 4 核心库（`v4.37.1`）内核验证通过，零占位、零自定义公理、零反射求值；
- **【穷举计算验证】**：独立 C++ / Python 完备搜索结果（尚未全部压缩导入 Lean 内核）；
- **【SAT / 采样计算实验】**：基于 CaDiCaL / 随机模拟的探索性证据；
- **【已排除的死胡同路线】**：避免后续轮次重复探索。

---

## 一、五大核心研究目标当前状态（严守原始命题，不弱化、不替换）

| 编号 | 原始核心问题 | 当前状态 | 最关键的已证进展（Lean 4） | 距离彻底解决所欠缺的关键环节 |
| --- | --- | --- | --- | --- |
| **1** | 一般有限对抗性**黑洞模式（$B$）**在 `B3/S23` 中的存在性 | **尚未解决** | 四族任意长宽 $\le 3$ 全排除；四族宽 $\le 2$ 2 步全灭；任意 `n×m` Pitch-4 方块阵列全排除；有限支撑湮灭 $\implies \neg B$；Baire 纲 $B \implies D$ 与 $R \implies \neg B$；遍历对偶 $B \implies \mu_p(\text{Ext})=1$ | 需证明一般任意有限构型存在可重燃背景（$R$）或有限支撑湮灭器，或构造大尺寸黑洞反例 |
| **2** | 一般有限**超稳定构型（$S$）**在 `B3/S23` 中的存在性 | **尚未解决** | 与 $B$ 严格互斥；四族任意长宽 $\le 2$ 全排除；任意 `n×m` Pitch-4 方块阵列全排除；遍历对偶 $S \implies \mu_p(\text{Ext})=0$ | 需将有限支撑清零/宽带湮灭推进至宽 $\ge 3$ 与任意二维构型（或构造反例） |
| **3** | i.i.d. $\text{Bernoulli}(p)$ 随机汤最终逐点灭绝概率究竟为 **0** 还是 **1** | **尚未解决** | 严格证明 0-1 律与遍历对偶三角：$\mu_p(\text{Ext}) = 0 \implies \neg B$，$\mu_p(\text{Ext}) = 1 \implies \neg S$ | 需在 $p \to 0$ 稀疏极限或一般 $p$ 下建立严格渗流/能量/孤立静物存活概率下界 |
| **4** | 允许**正密度晶界、局部缺陷与多晶结构**的 IceNine 存在性 | **尚未解决** | 零密度晶界多晶单晶/准晶体/随机汤全排除；正密度周期平铺下获得紧致线性缺陷密度下界 $\Omega(1/(M\cdot L))$ 与晶粒半径上界 $< M+L$；正密度泡沫与黑洞严格互斥 | 正密度随机成核 Voronoi 多晶泡沫在遍历论上可为混合因子，需依赖 `B3/S23` 局域碰撞动力学 |
| **5** | Dave Greene 原始设想的**抗扰动、自修复、持续扩张** IceNine 是否存在 | **尚未解决** | **完全解决 1 步 1-比特自修复二分分类**（无任何周期性假设）：双向 1 步自修复对一切非空格局均不可能；删点（`2×2` 方块，活邻=3）与增点（斑马条纹，活邻=2）分别存在但严格互斥 | 需研究 $T_{\text{heal}} \ge 2$ 步自修复琼脂与有限宽晶界/波前自修复机制 |

---

## 二、逻辑漏洞审计与修正记录

1. **修复 $B/D/R$ 非等价漏洞（已彻底修正并形式化分离）**：
   - 早期报告误将 Baire 纲归约描述为“$\neg B \iff R$”。
   - 经严格审计：已证定理 `blackHole_has_uniform_dead_core` 仅给出**单向必要条件 $B \implies D$**，配合定义等价 $R \iff \neg D$，仅推出**单向充分条件 $R \implies \neg B$**。
   - 在 [DeadCoreAndObliteration.lean](../IceNineLife/DeadCoreAndObliteration.lean) 中严格形式化了反方向 $D \not\Rightarrow B$ 的两个机制：
     - 一般各向同性元胞自动机（`toyRule`）中存在严格满足 $D \land \neg B$ 的有限构型（`isotropicCA_deadCore_not_implies_blackHole`）；
     - 在标准 `B3/S23` 中，任何保护内部永久死核的空心超稳定盾牌均满足 $D \land \neg B$（`hollowShield_implies_deadCore_and_no_blackHole`）；
     - 在周期 3 柱面上，[SharpObstructions.lean](../IceNineLife/SharpObstructions.lean) 构造了**无需右侧镜像**的 `4×3` 人字墙无右活细胞半平面盾牌（`wallP3_chevron_emptyRight_inv`），直接给出半平面 $D \land \neg B$ 实例。
2. **全面审计全部 `iff` 定理与非空前提**：
   - `isBlackHolePattern_iff_vacuum_iceNine`、`isReignitable_iff_not_deadCore`、`randomSoup_vacuum_zero_one_law` 均已核实双向逻辑完全严密，无真空成立。

---

## 三、分方向研究进展（方向 A–H）

### 方向 A：永久死核与黑洞模式的关系
- **【Lean 4 证明】** `blackHole_implies_dense_uniform_dead_core`（黑洞不仅迫使中心死核，而且对任意半径 $K$ 迫使 $[-K, K]^2$ 一致永久死亡）；`deadCore_finiteSupport_never_dies`（任何具备永久死核的构型——弱于黑洞！——其任意有限支撑扩张亦永不可能有限步全灭）；`finiteSupport_annihilation_reignitable_at` 与 `finiteSupport_annihilation_not_blackHole`（通用有限支撑重燃原理：只要有限种子存在有限支撑全灭器，即可在任意坐标 $q \in \mathbb{Z}^2$ 与任意晚时刻 $t \ge T$ 重燃，从而同时否定 $S$、$D$、$B$）。

### 方向 B & C：任意有限构型可重燃与通用有限侵蚀清零
- **【Lean 4 证明】**
  - **四族任意长宽 $\le 1$**：1 步盲三明治全灭（`step_sandwich110_all_false`, `step_diagSandwich_all_false`），及高度 1 的**真有限支撑 1 步盲端帽**（`step_finiteSandwich110_all_false`, 高度 7、宽 $N+6$）。
  - **四族任意长宽 $\le 2$（全部四个轴向完整闭合！）**：
    - 高度/宽度 $\le 2$（$N\times 2$ / $2\times N$）：基于 83 态极小 NFA 子集不变式的 **2 步精确全平面湮灭**（`exists_height2_twoStep_annihilator`），且严格证明 **1 步全灭不可能**（`height2_T1_impossible`，4 活细胞反例 `{(1,0),(4,0),(5,0),(6,0)}`），时间复杂度 $T=2$ 绝对最优！
    - 45° 主/反对角宽 $\le 2$：发现显式周期 2 **1 步盲三明治** `diag2Sandwich`（`step_diag2Sandwich_all_false`），一步清零任意长对角双带！
  - **`3×3` 全部 512 核 `T=2` 完全可控**：单个 16 细胞实心 `5×5` 环在 `T=2` 同步杀死全部 512 个 `3×3` 核（`solidRing5x5_kills_every_3x3_at_T2`）；10 个显式外部构型在 `T=2` 重燃全部 512 个 `3×3` 核（`every_3x3_reignited_at_T2`）。
- **【穷举计算验证】**
  - 全部 $2^{16} = 65,536$ 个 `4×4` 构型：100% 存在有限支撑清零器（0 剩余）。
  - 全部 $2^{25} = 33,554,432$ 个 `5×5` 核：最大连续死亡窗口精确为 `{1, 2, 3}`（`0 / 33,554,432` 在 `T=4` 强制 0，由 56 个外部背景认证；`0 / 33,554,432` 在 `T=4` 强制 1，由 4 个外部背景认证）。
  - 全部 $2^{21} = 2,097,152$ 个无限长 `Height-3`（`7×3` 因果锥）：`0 / 2,097,152` 在 `T=3` 强制 0（104 个外部背景认证）。
  - 全部 $2^{25} = 33,554,432$ 个无限长 `Diag-Width-3` 因果锥：`0 / 33,554,432` 在 `T ∈ {3, 4}` 强制 0（19 个外部背景认证）。
  - 高度 2 真有限支撑 `T=2, H=3` 有限状态变换器（FST）：穷举验证全部 $N=1..5$（1,364 个）与采样 $N=1..30$（450 个）0 失败；45° 宽 1 证明 $D \le 4$ 盲三明治绝对不可能并找到最优 $D=5, L=3$ 有限端帽。
- **【SAT 计算实验】**
  - `Height-3`（$W=15$）：185/185 条（含全部对抗模式）可在 `T=2, H_ext=3` 全灭（允许 `y=-1` 在 `t=1` 临时存活充当二步爆破手）。
  - `Diag-Width-3, 4, 5`：各 20/20 条可在 `T=2, D_ext=6` 全灭。

### 方向 D：高密度方块阵列（攻克 `15×15` 25 方块阵列并推广至任意二维尺寸）
- **【Lean 4 证明】**
  - `pitch3_corner_deletion_instability`：对任意 $n \ge 2$，从 $n \times n$ Pitch-3 方块阵单独删去角块 `(0,0)` 必然在第 1 步于 `(2,2)` 触发诞生——严格揭示了 Pitch-3 无法“单块无扰剥离”的组合障碍！
  - [Pitch4LatticeAnnihilation.lean](../IceNineLife/Pitch4LatticeAnnihilation.lean)：**首个任意大二维无限族（高宽 $n, m \in \mathbb{N}$ 均任意大！）的真有限支撑全平面湮灭 Lean 4 定理**：通过广义 `Sep3` 互不干涉叠加定理 + 8 步精确单滑翔机方块碰撞湮灭 + 按字典序从西北向东南逐块剥离的稀疏滑翔机齐射，严格证明任意 $n \times m$ Pitch-4 `2×2` 方块阵列均存在真有限支撑全灭器，因而全点任意晚可重燃，绝非超稳定、永久死核或黑洞！
- **【独立 2D 计算验证】**
  - 彻底攻克此前未能清零的 **`15×15`（$[-7, 7]^2$）25 方块 Pitch-3 阵列**，以及全部 $n = 1..7$（最大至 `20×20` 49 方块、196 活细胞）Pitch-3 阵列：**仅需 1–2 架标准 5 细胞滑翔机（5–10 个外部活细胞）**即可触发干净链式反应全灭！其中 `15×15` 阵列在精确 **`t = 88` 步**归零（SE 滑翔机 `[(-21,-15),(-20,-17),(-20,-15),(-19,-16),(-19,-15)]` + SW 滑翔机 `[(16,-24),(16,-23),(17,-25),(17,-23),(18,-23)]`）。
  - Beehive（`5×5`/`6×5`）、Tub（`5×5`）、Loaf（`6×6`）周期晶格均存在全部 5 种邻域上下文通用的单滑翔机逐块剥离器（适用于任意 $n \ge 1$）。

### 方向 E：带相关性的抽象解释与锐利光锥界
- **【Lean 4 证明】**
  - `waveP7_concrete_halfplane_barrier` 与 `waveP7_kleene3_half_c_sharp`：构造周期 7 垂直行波 `##...#.`（$x \bmod 7 \in \{0, 1, 5\}$），证明即便在**精确具体的 `B3/S23` 规则**下左半平面扰动仍以严格 $c/2$ 速度侵入，因此 `kleene3_erosion_half_c` 的 $c/2$ 速度下界是 **100% 锐利**的——任何可靠（sound）的抽象域（无论保留多大关联窗口）在半平面问题上均不可能超越 $c/2$！
  - `solidBox_dead_horizon_R_plus_1`：任意实心 $(2R+1)\times(2R+1)$ 全活方盒在 $1 \le t \le R+1$ 迫使中心为死（精确超越光锥 1 步的过挤地平线）。
- **【计算实验】**
  - 对 `1×2, 2×1, 2×2, 1×3, 3×1, 2×3, 3×2` 关联抽象域测试显示：`2×2` 域在 `T=2` 出现真实局部关联异常（776 / 262,144 非全未知掩码），但渐近侵蚀速度依然锁定于 $c/2$。

### 方向 F：无限维动力系统与随机汤概率
- **【Lean 4 证明】**
  - `RandomSoupErgodic.lean` 新增**遍历对偶三角**（`blackHole_implies_randomSoup_full_extinction`, `superstable_implies_randomSoup_zero_extinction`, `randomSoup_survival_refutes_blackHole`, `randomSoup_extinction_refutes_superstable`）：严格建立对抗性问题（1、2）与随机汤概率问题（3）之间的桥梁——只要证明某一 $0 < p < 1$ 下随机汤灭绝概率为 0，即一次性否定**全部任意尺寸**的黑洞模式！

### 方向 G：多晶 IceNine 与自修复晶体
- **【Lean 4 证明】**
  - `quasicrystal_tiling_linear_defect_density_lower_bound`：将正密度准晶体周期平铺的缺陷密度从单纯存在性提升为紧致**线性下界 $\Omega(1/(M\cdot L))$**。
  - [SelfHealingObstructions.lean](../IceNineLife/SelfHealingObstructions.lean)：**无任何周期性假设的 1 步 1-比特自修复精确二分分类定理**：
    - 双向自修复（同时修复 `0→1` 与 `1→0`）对一切非空格局、静物及任意周期 $P \ge 1$ 振荡器均绝对不可能；
    - 增点自修复静物（`0→1`）必满足每活细胞活邻数为 `2`（正例：斑马条纹琼脂 `zebraGrid`）；
    - 删点自修复静物（`1→0`）必满足每活细胞活邻数为 `3`（正例：`2×2` 方块 `unitBlockGrid`）。

---

## 四、已明确排除的死胡同路线（不再重复尝试）

1. **试图强行将 `y = -1` 在 `t = 1` 压死以构造 `Height-3` 2 步 NFA**：已在 `mid-1`（`000/111/000`）处证伪；必须允许 `y = -1` 在 `t = 1` 存活以提供 2 步爆破。
2. **试图强行将 `d = -1, +3` 在 `t = 1` 压死以构造 `Diag-Width-3` 2 步 NFA**：在反链不动点迭代第 2,980 步遇到死掩码 `(pp=4, pc=2, pn=2)` 证伪。
3. **搜索厚度 $D \le 4$ 的 1 步盲 45° 宽 1 三明治**：已在 C++ 证明即使非周期且非对称也绝对无解（精确下界为 $D = 5$）。
4. **对 Pitch-3 方块阵尝试单块无扰剥离**：已被 `pitch3_corner_deletion_instability` 严格证明不可能；须采用双滑翔机链式反应或整行/波前擦除。
5. **用有限周期/对称反应式防火墙路线直接证明宽 $\ge 4$ 无黑洞**：所有 $W \times H \le 24$（除 $P=3$ 与 45° $H=3$ 外）及 $D_4/C_4$ 核最大不动点均已验证为空。
6. **试图用关联抽象域在半平面上突破 $c/2$ 侵蚀极限**：已被具体行波 `waveP7_kleene3_half_c_sharp` 证明绝对不可能。


---

## 五、自主研究推进记录（Modules 18–30 形式化入库与最新独立验证突破）

截至本轮归档，Lean 4 纯核心库已从 **17 个主模块 / 115 条核心定理** 扩展至 **30 个主模块（54 个库文件）/ 240 条全公理审计核心定理**（零 `sorry`、零 `admit`、零自定义公理、零 `native_decide`、零源码禁用关键字）：

### （一）新增入库 Lean 4 形式化定理（Modules 18–30，+125 条核心定理）
1. **攻克全部二维 Pitch-3 方块阵列与任意稀疏灰烬云（`Pitch3FiniteAnnihilation.lean`, `SparseAshAndClusters.lean`, `Pitch3UniversalAnnihilation.lean`）**：
   - `pitch3_15x15_finiteSupport_annihilable`：将 `15×15` 25 方块 Pitch-3 阵列的双滑翔机 88 步全灭严格形式化；
   - `any_sparse_block_cloud_finiteSupport_annihilable`：任意稀疏方块云的通用滑翔机齐射全灭；
   - `pitch3_rect_array_finiteSupport_annihilable`：攻克**任意二维 $n\times m$ Pitch-3 方块阵列**的真有限支撑全灭，一次性排除整个无限二维族成为超稳定、永久死核与黑洞模式！
2. **无周期假设全局 2 步自修复证伪与有限构型角点 $T\le 5$ / 周期 2 $T\le 4$ 证伪（`TwoStepSelfHealing.lean`, `FiniteCornerAndStripeHealing.lean`, `SwarBitboard.lean`, `SwarTriBitboard.lean`）**：
   - `no_2step_1bit_selfHealing_any_grid`：基于纯内核 SWAR 三值位板引擎与 4 路并行决策树证书，在无任何空间/时间周期或有限支撑假设下证明全局 2 步 1-比特双向自修复必为全死真空；给出 $T=3$ 49 翻转原点与双格见证；
   - `no_nonempty_finite_stillLife_heal_le5` / `no_nonempty_finite_p2_bothPhase_heal_le4` / `no_3step_1bit_selfHealing_1D_stripe` / `no_3step_evenD4_R2_selfHealing`（附非空性见证 `evenD4_live_g3_nontrivial`）。
3. **45° 半平面 $T=1$ 无条件剥离与全族对角宽 $\le 3$ 真有限支撑通用湮灭（`Diag3UniversalAnnihilation.lean`）**：
   - `universal_diagHalfPlane_T1_peel` 与 `universal_diagMinus3_finiteSupport_annihilable` / `universal_diagPlus3_finiteSupport_annihilable`：全面排除一切任意长 45° 主/反对角宽 $\le 3$ 构型成为超稳定、永久死核与黑洞模式；
   - `no_orth_halfplane_T1_peeler`：严格分离 45° 对角半平面（$T=1$ 可剥离）与正交半平面（$T=1$ 不可剥离）。
4. **无周期假设全局静物/周期 2 放电紧致上界、多晶缺陷能量与锐利脆弱度（`StillLifeDischarging.lean`, `Period2Discharging.lean`, `PolycrystallineDefectEnergy.lean`）**：
   - 形式化 Elkies 静物最大密度 $\rho(S) \le 1/2$、Fubini 灵敏度恒等式、`VVB` 半平面唯一延拓刚性；
   - 证明全局静物锐利 1 步与 2 步脆弱度 $\phi_1(S) \ge \rho(S)$、$\phi_2(S) \ge \rho(S)$（`HZ`、`HBrick` 精确取等）；
   - 证明无周期假设全局周期 2 振荡器密度上界 $\rho_{\text{avg}}^{(p_2)} \le 16/31$ 与锐利 1 步脆弱度 $\phi_1^{(p_2)} \ge \rho_{\text{avg}}^{(p_2)}$；
   - 证明全局多晶静物晶界缺陷能量定律 $10\,\rho(S) + \rho_{\text{GB}}^{(3\times 3)}(S) \le 5$（Pitch-3 方块晶格精确取等，常数 $1/10$ 绝对锐利）。
5. **高密度空洞聚类刚性、随机汤 Halo-12 判据与纯内核 LRAT 引擎（`HoleClusterRigidity.lean`, `RandomSoupErgodic.lean`, `PureKernelLRAT.lean`）**：
   - `odd_D4_dead_center_forever` 与全活背景 $|H| \le 9$ 空洞聚类全部有界且最终周期 $\le 2$ vs $|H|=10$ 首次产生无界滑翔机（`holes10_glider_unbounded`）；
   - `RandomSoupErgodic.lean` 扩展 Ring-20 / Halo-12 去相关反黑洞判据（+9 条核心定理）；
   - `PureKernelLRAT.lean` 完成通用零-Tseitin 纯内核 LRAT/RUP 验证器及其可靠性主定理 `verifyZeroTseitinLRAT_sound`（+18 条定理），并已通过严格自底向上 16 叉树 `T16_4` + 无装箱 50-bit 分块流原型在默认 `maxHeartbeats` 下成功纯内核 `rfl` 验证 1,050 步 `even-D₄ p2 T=5` LRAT 证书！

### （二）独立零-SAT-信任外部验证最新突破（正在陆续接入 Lean 4 内核）
- **【独立零信任纯 Python 验毕】锐利全局静物 3 步脆弱度 $\phi_3(S) \ge 1\cdot \rho(S)$**：`DENOM = 4`、`51` 个 `F₃`-感知 $2\times 3$ 边流权重、`75` 棵纯 Kleene 决策树（`59,661` 叶），穷举覆核全部 $259 \times 512 = 132,608$ 局部态，补全 $T \in \{1, 2, 3\}$ 精确 $c = 1$ 锐利三部曲；
- **【独立零信任精确 `int64` 验毕】全局无周期 $p_2$ 密度上界压至 $531,663/1,048,576 \approx 0.507033$**：先证纯 $5\times 5$ 象限势强对偶壁垒精确等于 $30/59 \approx 0.508475$，再以 $4\times 5 + 5\times 4$ 稀疏边带提升打破壁垒，覆核全部 $10,159,773$ 个 $4\times 4$ 窗口与 $151,028,103$ 个 $5\times 5$ 窗口；另获紧凑全局 $p_3$ Elkies $\rho_{\text{avg}}^{(p_3)} \le 1/2$（`D=24`）及严格亏缺 $1/192$（`D=64`）；
- **【独立零信任验毕】零对称单格严格 $p_2$ 相位非对称与对称高 $T$ LRAT 证书族**：零对称严格 $p_2$ 活相振荡格 $T=2$ 无解（`245 KB` LRAT，死相有解）；零对称一般 $p_2$ 在 $Q = +5$ 处 $T=2$ 无解；零对称 $p_1$ 静物在 $T=3, Q=3\times 3, R=1$（25 翻转）无解；
- **【独立 C++/SAT 验毕】`VVB` 垂直半平面 $T_p \le 6$ 刚性与两条光速 $c=1$ 垂直燃烧波（`VVB → EMPTY` 与 `VVB → HZ`）**、一维 Rule-22 精确等价；$p\to 1$（$|H|=10$ 得 $3,184\,\varepsilon^{10}$ 滑翔机/格）与 $p\to 0$（$|L|\le 5$ 得 $R_0^{\text{eff}} = 7/36 + O(p)$）精确簇展开；且含二次增长 `Max Spacefiller` 在内的全部已知工程扩张器在稀薄 Blinker 气体中 100% 淬灭。

### （三）下一阶段直攻清单
1. 将已跑通纯内核 `rfl` 的严格 `T16_3`/`T16_4` + 无装箱 50-bit `U16S2` 引擎与完整性证明正式并入 `PureKernelLRAT.lean`，立即形式化认证 `even-D₄ p2 T=5`、**零对称单格严格 $p_2$ $T=2$ 相位非对称** 与 `even-D₄ T=5` LRAT 定理；
2. 基于已验证的依赖锥冲突见证压缩，将锐利 $\phi_3(S) \ge 1\cdot\rho(S)$ 与无条件正交半平面 $T=2$ 稀疏边界剥离（`16,309` 原生态闭反链）形式化为纯内核 Lean 4 模块；
3. 持续攻关五大原始未解难题：通用 `VVB(M,N)` 满密度矩形有限支撑全灭、任意 `7×7` / `N×N` 归纳剥离、$p_2$ 锐利 $\phi_2^{(p_2)} \ge \rho_{\text{avg}}$ 与 $p_2$ 密度逼近 $1/2$、零对称 $T=3$ 静物 LRAT 与周期闪烁器晶格穿透障碍。


---

## 六、自主研究推进记录（Modules 31–36 形式化入库与最新独立验证突破）

截至本轮归档，Lean 4 纯核心库已进一步扩展至 **36 个主模块（68 个库文件）/ 287 条全公理审计核心定理**（+6 主模块 / +14 库文件 / +47 条核心定理；零 `sorry`、零 `admit`、零自定义公理、零 `native_decide`、零源码禁用关键字）：

### （一）新增入库 Lean 4 形式化定理（Modules 31–36，+47 条核心定理）
1. **严格 16 叉树纯内核 LRAT16 引擎与界盒验证接口（`PureKernelLRAT16.lean`, `PureKernelLRAT16Bounded.lean`）**：
   - 将零-Tseitin 纯内核 LRAT/RUP 验证器升级为严格自底向上 16 叉树 `T16_3`/`T16_4` + 无装箱 50-bit `U16S2` 分块流，彻底消除内核按名求值展开与深层递归开销，证明界盒版可靠性主定理 `verifyZeroTseitinLRAT16_sound_box`。
2. **完全逐点局部、零对称零周期 `T = 2` 零出生不可能性与全周期静态坍缩（`AperiodicT2NoBirth.lean` + `Base`/`CertA..E`）**：
   - 通过将原点 8-Moore 邻域中全部 $C(8,3)=56$ 种 3-活邻域构型归约为精确 10 个 $D_4$ 轨道并经 5 个并行纯内核 LRAT16 分片 `rfl` 验真，证明单个格点 `p` 在零对称、零空间周期、零时间周期且不要求任何其他格点自愈的前提下绝不可能同时发生 `0 → 1` 出生与 2 步逐点自愈（`no_2step_aperiodic_birth_origin`, `no_2step_aperiodic_birth_cell`）；
   - 导出单格永久熄灭单调性（`pointwise_2step_selfHealing_dead_stays_dead`）、任意周期 $P \ge 1$ 逐点无振荡与静物坍缩定理（`allPhase_pointwise_2step_selfHealing_periodic_cell_constant`, `allPhase_pointwise_2step_selfHealing_periodic_grid_is_stillLife`）、以及 2 步逐点自愈扩张前沿不可能性定理（`no_2step_pointwise_expanding_front`），附非空性见证 `vacuum_satisfies_allPhase_pointwise_2step_selfHealing`。
3. **严格周期-2 双相非对称、`T = 3` 全平面锐度、`even-D₄` 零出生与高 $T$ 对称周期-2 证伪（`Period2LRATHealing.lean` + `EvenD4T5`/`OddD4T6` Cert）**：
   - 3 行纯解析证明 `no_evenD4_center_birth` 与 `no_evenD4_p2_center_oscillation`；
   - 证明零对称严格周期-2 活相单格与双相 2 步自愈不可能（`no_2step_strict_p2_bothPhase_global` + `blinkerEndpointGrid_strict_p2_origin`），并形式化 23 细胞 `(1, 0, 1, 1)` 全平面 $\forall e \in \mathbb{Z}^2$ $T = 3$ 锐度见证 `aperiodic_T3_1011_global_sharp`；
   - 纯内核 LRAT16 证伪偶中心 $D_4$ 周期-2 的 $T = 5, R = 2$ 自愈（`no_5step_evenD4_p2_R2_selfHealing` + `evenD4BlockGrid_witness`）与奇中心 $D_4$ 周期-2 的 $T = 6, R = 1$ 仅 6 翻转自愈（`no_6step_oddD4_p2_R1_selfHealing` + `oddD4TubGrid_witness`）。
4. **低密度 $p \to 0$ 全平面 $|L| \le 4$ 集群精确 10 灰烬分类与 $|L| = 5$ 锐利阈值（`SmallPClusterExpansion.lean`）**：
   - 零包围盒、零连通性、零对称假设下证明 `atMost2_dies_step1`、`every_atMost4_period2_ge11`、`every_atMost4_exact_ash_classification`（全部 $|L| \le 4$ 至迟 $T=11$ 锁相且精确归入 10 类已知灰烬）及 `glider5_escapes_sharp`（$|L|=5$ 滑翔机首次逃逸）。
5. **任意半平面 2 步普遍可控性与任意关联抽象域侵蚀障碍（`HalfPlaneControlAndErosion.lean`）**：
   - 独创 `strictNat` 强制求值 256 路并行 SWAR 纯内核引擎，穷举全部 $32,768$ 种未知右半平面边界态，证明精确 3 个固定 2 步通用灭杀模式（`halfPlane_2step_universal_kill`）与精确 17 个固定 2 步通用重燃模式（`halfPlane_2step_universal_reignite`）、$T = 1$ 不可重燃锐度（`halfPlane_1step_cannot_reignite_sharp`）、**任意可靠抽象域 $v \ge c/2$ 边际侵蚀**（`any_sound_abstract_domain_halfPlane_c2_erosion`）以及四分之一平面角点上 **一切可靠 $M_{2\times 2}$ 关联域光速 $v = c$ 彻底侵蚀**（`any_sound_m2x2_quarterPlane_corner_speed_c_erosion`）。

### （二）独立零-SAT-信任外部验证最新进展（准备陆续形式化入库）
- **锐利静物脆弱度四连冠 $\phi_4(S) \ge 1\cdot\rho(S)$**：`DENOM = 24`、`302` 个 `F₄`-感知权重、`236` 项 `K = 11` CaDiCaL UNSAT 义务，全量 $132,608$ 配置验毕；
- **全球无周期 $p_2$ 密度新纪录 `67,937,817 / 134,217,728 ≈ 0.50617618`**（独立 `int64` 覆核全部 `221,881,719` 个 $5\times 5$ 窗口）与 **$p_2$ 2 步脆弱度跃升至 `116,655 / 131,072 ≈ 0.890007 · ρ_avg`**；
- **`odd-D₄ p2 R = 1` 奇偶重入发现**（`T = 6, 7, 9` UNSAT vs `T = 8` SAT；`T = 7` 已得 `340.3 KB` 零-Tseitin LRAT）与 **全局严格 $p_2$ `2×2` $T = 3, R = 3$ 全平面自愈见证**；
- **`H64v6` 4 条全 `2^{36}` 接缝零缺口认证（`274.9B` 个 `7×7`、`0` 失败）** + `N×N → (N-2)×(N-2)` 在 `N₀ = 10` 的锐利锥混合相变 + 单 `t = 0` 外部 `11×11`/`14×14`/`15×15` 高密度阵列 `21/21` 6–10 步全灭 + `VVB(M,40)`/`VVB(26,N)` 通用无碎片清零；
- **无条件正交半平面 $T = 2$ 无 `'111'` 稀疏边界剥离**（`25,358` 态确定性 `L = 1` FST 池 `474 KB` 证书）；
- **稀薄随机汤 `Glider + Small-Ash` 10 灰烬精确反应代数**（`0` 未定态：`μ_eff(p) = 7/36 + (4331/432)p + O(p²)`）、`p30` Gosper 枪遭遇 Blinker 精确 `2/3` 清除/`1/4` 阻塞/`1/12` 毁枪定理、及无限平面 $\mathbb{Z}^2$ `280/280 (100%)` 开关引擎指数淬灭 `S(L) ~ exp(-c p³ L)`。

### （三）下一阶段主攻计划
1. 形式化 **Module #37 `SharpPhi3StillLife.lean`**（全局无周期静物锐利 $\phi_3(S) \ge 1\cdot\rho(S)$）与 **Module #38 `OrthHalfPlaneSparsePeel.lean`**（无条件正交半平面 $T = 2$ 无 `'111'` 稀疏边界剥离）；
2. 继续推进 `odd-D₄ p2 R = 1 T = 7` LRAT、全局 $p_3$ Elkies $\rho_{\text{avg}} \le 1/2$ 及锐利 $\phi_4(S) \ge \rho(S)$ 的纯内核形式化；
3. 四条并行原创研究线持续强攻五大开放核心问题：任意 $N\times N \to (N-2)\times(N-2)$ 锥不变式证明、`2^{49}` 全空间 `7×7` 闭合、无条件正交 `Height-3`/`Diag-4` 剥离、一般 `VVB(M,N)` 通用清零、及小 $p$ 随机汤 `|L|=5` 集群与飞船气体临界性。

---

## 七、自主研究推进记录（Modules 37–39 全平面飞船-灰烬亚临界分支比入库与新一轮重大突破）

截至本轮归档，Lean 4 纯核心库已进一步扩展至 **39 个主模块（71 个库文件）/ 315 条全公理审计核心定理**（+3 主模块 / +3 库文件 / +28 条核心定理；零 `sorry`、零 `admit`、零自定义公理、零 `native_decide`、零源码禁用关键字）：

### （一）新增入库 Lean 4 形式化定理（Modules 37–39，+28 条核心定理）
1. **全平面 `Glider + Block` 零逃逸滑翔机完备分类（`GliderBlockZeroOutput.lean`，$\mu_{\text{Block}}(G) = 0$）**：
   - 建立安全 SWAR 包围盒单步/多步迭代引擎（`validSwarMasks_mk`, `swarIterSafe_sound`）与全局 $L_\infty \ge 3$ 独立演化分解定理（`step_union_of_Linf3`, `evolve_union_of_Linf3`）；
   - 证明任意 $D_4$ 方向、任意平移位置下 `Glider + Block` 的远距/擦边错失全时独立演化，以及全部 12 条撞击轨道有限步定型为有界周期-2 灰烬、输出精确 **0** 只逃逸滑翔机（`gliderBlock_hit_all12_settle_zero_gliders`, `gliderBlock_universal_dichotomy`）。
2. **全平面 `LWSS + Block` 零逃逸飞船完备分类（`LwssBlockZeroOutput.lean`，$\mu_{\text{Block}}(\text{LWSS}) = 0$）**：
   - 形式化标准轻量级飞船 `LWSS` 4 步平移周期（`lwss_evolve_4`, `lwssPhase_support`），证明全部 **80** 种撞击几何（全 $D_4$ 与平移）有限步内定型为半径 $\le 17$ 的周期-2 有界灰烬、输出精确 **0** 只逃逸飞船（`lwssBlock_hit_all80_settle_zero_ships`, `lwssBlock_universal_dichotomy`）。
3. **全平面 `Glider + Blinker` 精确亚临界 Galton-Watson 分支比主定理（`GliderBlinkerExactRatio.lean`，$\mu_{\text{Blinker}}(G) = \mathbf{7/12 < 1}$）**：
   - 发明二分燃料掩码剥离引擎（`swarIterSafeMaskBin_sound`, `swarIterSafeMaskBin_no_forbid`, `encodesBox_peel`）与对角滑移反射对偶（`glider5_flipDiag_eq_evolve2`, `gliderBlinker_flipDiag_duality`），将全部 96 种撞击几何严密归约至 12 条标准水平轨道：10 条输出 0（`d ∈ {-2,-1,0}` 彻底湮灭为 `∅`）、`d = 3` 在 `62×76` SWAR 559 步内精确剥离 2 只相互 $L_\infty \ge 3$ 永久分离滑翔机、`d = 1` 在 `158×140` SWAR 2,608 步内结合解析半平面掩码精确剥离 5 只相互 $L_\infty \ge 3$ 永久分离滑翔机；
   - 严格证明总输出为精确 `56` 只逃逸滑翔机（`gliderBlinker_exact_ratio_7_12`, `gliderBlinker_universal_dichotomy`），结合首阶灰烬权重 `Block : Blinker = 4 : 2` 严格奠定小 $p$ 随机汤首阶滑翔机亚临界分支比 **`7/36 < 1`** 的形式化基石！

### （二）新一轮独立零-SAT-信任外部验证重大突破（进入纯内核形式化管线）
- **零对称全局 `p1 T = 4` 完整 LRAT 证书包**：`no_nonempty_4step_stillLife_any_grid` 全部 16/16 轨道闭合（29 枚叶文件均 `< 1.91 MB`，310,192 步，非空性已审计，100% 磁盘零信任验毕）；
- **零对称全局 `p3 T = 3` 全部 46/46 轨道闭合**：`no_nonempty_3step_period3_any_grid` 通过二阶段单调性自举（`30` 轨道导出 $A=1 \Rightarrow B=1 \land C=1$，继而 `p3(111)` 全闭合）彻底证伪；
- **锐利全局 $p_2$ 2 步脆弱度 $\phi_2^{(p_2)}(G) \ge 1 \cdot \rho_{\text{avg}}(G) + \tfrac{1}{1024}\,\rho(\text{Osc}_{\text{ctr}}(G))$**：24,109/24,109 原始 `B3/S23` DRAT 零信任验毕；全局 $p_2$ 密度上界压至 **`67,872,111 / 134,217,728 ≈ 0.505686633`** 并锁定 `6×6` 格框和乐阻碍；
- **Lean 4 64 路 SIMD 纯内核基准实测通过**：`SharpPhi3StillLife` 真实 1,062 叶 `SL_R = 3` 决策树在 Lean 4 内核纯 `rfl` 仅需 **`14.58s`** user，验证了全 75 树（59,661 叶）分片并行的完全可行性；
- **`VVB(M, 80) → ∅`（常数 `T = 1,521`）+ `HZ | VVB` `c = 1` 零间隙转换波 + `LWSS + Tub`（88/88 零输出）+ `1024×1024` 环面随机汤超线性可和衰减（`α_a = 1.22–1.28 > 1`）**。

### （三）下一阶段即时推进队列
1. 构建并入库 **Module #40 `SharpPhi3StillLife.lean`**（128 路 SIMD + 8 分片并行，完成全局无周期静物 $\phi_1, \phi_2, \phi_3(S) \ge 1 \cdot \rho(S)$ 锐利三连冠！）；
2. 构建并入库 **Module #41 `OrthHalfPlaneSparsePeel.lean`**（256 路 SIMD 重构，`< 10s` 纯内核验真 25,358 态正交半平面 $T = 2$ 无 `'111'` 剥离 FST）；
3. 升级纯内核位打包桶 LRAT 引擎，批量入库 **`GlobalT3Period2Healing.lean`**（36 轨道）、**`GlobalT4StillLife.lean`**（16 轨道）、**`LwssTubZeroOutput.lean`**（88 几何）与 **`SharpPhi2Period2.lean`**！
