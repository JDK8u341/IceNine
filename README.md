# IceNine：康威生命游戏（B3/S23）中 IceNine、多晶晶界缺陷、黑洞/超稳定阻碍、自修复分类与随机汤遍历理论的 Lean 4 形式化研究

本项目使用 **Lean 4**（`v4.37.1`，纯核心库、零外部依赖）对标准康威生命游戏（Conway's Game of Life，规则 `B3/S23`，定义在无限二维格点 $\mathbb{Z}^2$ 上）中的五大核心难题——**IceNine 存在性**、**Dave Greene 式多晶晶界与自修复晶体**、**对抗性黑洞模式（Black Hole Pattern）**、**超稳定构型（Superstable Pattern）** 与 **随机汤（Random-Soup）遍历理论**——开展持续原创数学研究与严格形式化证明。

- **零 `sorry`**：全部 **36 个主模块（68 个库文件）、287 条核心定理** 均由 Lean 4 内核完整验证通过；
- **零自定义公理 / 零 `native_decide`**：全部 287 条核心定理均经 [VerifyAxioms.lean](VerifyAxioms.lean) 内核公理审计，仅依赖 Lean 4 标准基础公理（`[propext, Classical.choice, Quot.sound]` 及其子集），零 `Lean.ofReduceBool`、零 `trustCompiler`；
- **零 Mathlib 依赖**：纯 Lean 4 核心库构建（含自研纯内核 SWAR 2D 二值/三值位板引擎、严格 `strictNat` 256 路并行 SWAR 引擎与零-Tseitin 纯内核 16 叉树 LRAT16 验证器），GitHub Actions 自动全量编译与公理审计可复现；
- **严格区分证据层级**：文档明确区分【Lean 4 内核形式化证明】、【独立零-SAT-信任程序验证】、【SAT/穷举计算实验】与【尚未解决的开放问题】，绝不将单向蕴含包装为等价定理。

---

## 一、研究结论全景（严格区分“已证”与“未解”）

### （A）已严格形式化证明的定理（Lean 4，36 主模块 / 68 文件 / 287 条核心定理，零 `sorry`）

1. **对抗性单晶 IceNine 不存在性与黑洞/超稳定互斥（`IceNine.lean`, `BlackHoleSuperstable.lean`）**
   - 即使允许随外部背景 $c$ 任意变化的空间平移 $v \in \mathbb{Z}^2$、$D_4$ 旋转/镜像与双向整数时间偏移 $\phi_2 - \phi_1 \in \mathbb{Z}$，**任何非消亡目标轨迹 $A$** 均不存在对抗性 IceNine；任何对抗性 IceNine 必退化为对抗性黑洞模式；
   - 黑洞模式与一般超稳定构型、受保护格超稳定构型及窗口超稳定构型均严格互斥。
2. **允许永久缺陷、晶界与错位的多晶对抗性 IceNine 及多晶缺陷能量（`Density.lean`, `DefectIceNine.lean`, `Polycrystalline.lean`, `PolycrystallineDefectEnergy.lean`）**
   - 有限缺陷无法产生无限非消亡晶体/准晶体；渐近零密度缺陷迫使目标非消亡集渐近密度为 $0$；
   - 允许无穷多晶畴 + 零密度永久晶界时，任何严格非周期准晶体与非空空间周期晶体/琼脂均不存在多晶 IceNine；
   - **正密度 Voronoi 多晶泡沫定量限制**：周期平铺 `tiledGrid R M` 上任意无缺陷单晶块半径严格小于 $M + L$，缺陷+晶界具有紧致线性下界 $\Omega(1/(M\cdot L))$（`quasicrystal_tiling_linear_defect_density_lower_bound`）；正密度多晶泡沫仍与黑洞模式严格互斥；
   - **全局静物多晶晶界缺陷能量定律（`stillLife_defect_energy_3x3_box`, `stillLife_defect_energy_no_density_gt`）**：对**任意**静物（无任何周期性假设），恒有 $10\,\rho(S) + \rho_{\text{GB}}^{(3\times 3)}(S) \le 5$（即正密度晶界缺陷强制严格密度亏缺 $\rho(S) \le \tfrac{1}{2} - \tfrac{1}{10}\,\rho_{\text{GB}}^{(3\times 3)}(S)$），且由 Pitch-3 方块晶格（`pitch3BlocksGrid_sharp_defect_energy`，$\rho=4/9,\,\rho_{\text{GB}}=5/9$）**精确取等、常数 $1/10$ 绝对锐利**！
3. **黑洞（$B$）/ 永久死核（$D$）/ 可重燃（$R$）/ 超稳定（$S$）精确逻辑分离、半平面可控性/关联抽象域侵蚀障碍与大族通用有限支撑全灭**
   - **精确逻辑分离（`BlackHoleObstructions.lean`, `DeadCoreAndObliteration.lean`）**：$B \implies D$（Baire 纲）、$R \iff \neg D$、$R \implies \neg B$ 为单向充分条件；反方向 $D \not\Rightarrow B$ 已通过一般各向同性元胞自动机 `toyRule`、空心盾牌与 `P=3` 无镜像人字墙严格分离；
   - **任意半平面 2 步普遍可控性与任意关联抽象域侵蚀障碍（`HalfPlaneControlAndErosion.lean`）**：
     - 对**任意**未知右半平面格局（全部 $32,768$ 种 `5×3` 界面态），左外侧仅需 **3 个固定模式**即可 2 步普遍灭杀边界（`halfPlane_2step_universal_kill`）、仅需 **17 个固定模式**即可 2 步普遍重燃边界（`halfPlane_2step_universal_reignite`），且 $T=1$ 绝对不可重燃（`halfPlane_1step_cannot_reignite_sharp`，时间最优）；
     - 由此严格证明：**任意**可靠抽象域（无论多高阶关联！）对未知右半平面的边际安全推进必受 $v \ge c/2$ 普遍侵蚀（`any_sound_abstract_domain_halfPlane_c2_erosion`）；进一步在四分之一平面角点上，全部 16 种 `2×2` 局部态均可在 1 步内由外部实现（`quarterPlane_1step_full2x2_realizable`），迫使一切可靠的 $M_{2\times 2}$ 局部关联域在角点处遭受**光速 $v = c$ 彻底侵蚀至 $\top$**（`any_sound_m2x2_quarterPlane_corner_speed_c_erosion`）！
   - **四族宽 $\le 3$ 无黑洞 + 45° 对角宽 $\le 3$ 与正交宽 $\le 2$ 全面排除 $S, D, B$**：
     - 高度/宽度 $\le 3$：15 态周期 3 防火墙排除全部黑洞（`no_height3_blackHole_pattern`, `no_width3_blackHole_pattern`）；
     - 高度/宽度 $\le 2$：83 态极小 NFA **2 步全平面湮灭**（`exists_height2_twoStep_annihilator`）+ $T=1$ 不可能（`height2_T1_impossible`，时间最优）；高度 $\le 1$ 具有**真有限支撑 1 步盲端帽**（`FiniteSupportCaps.lean`）；
     - **45° 主/反对角宽 $\le 3$ 真有限支撑通用湮灭（`Diag3UniversalAnnihilation.lean`）**：证明**无条件 45° 对角半平面 $T=1$ 剥离定理**（`universal_diagHalfPlane_T1_peel`），推出**任意长 45° 主/反对角宽 $\le 3$ 有限构型均存在真有限支撑全灭器**（全面排除其为超稳定、永久死核与黑洞），并与**正交半平面 $T=1$ 剥离不可能**（`no_orth_halfplane_T1_peeler`）形成严格几何分离！
   - **高密度二维方块阵列与稀疏灰烬云的真有限支撑全灭（`Pitch4LatticeAnnihilation.lean`, `Pitch3FiniteAnnihilation.lean`, `Pitch3UniversalAnnihilation.lean`, `SparseAshAndClusters.lean`）**：
     - 攻克任意 $n\times m$ **Pitch-4 方块阵列**（8 步单滑翔机逐块剥离）、**任意稀疏方块云**（`any_sparse_block_cloud_finiteSupport_annihilable`）、**`15×15` 25 方块 Pitch-3 阵列**（双滑翔机 88 步链式反应全灭），并彻底攻克**任意二维 $n\times m$ Pitch-3 方块阵列**（`pitch3_rect_array_finiteSupport_annihilable`，任意大高宽的真有限支撑通用全灭！），从而全数排除其为超稳定构型、永久死核与黑洞模式！
4. **Dave Greene 自修复晶体：无周期假设逐点 2 步零出生/全周期坍缩/扩张前沿障碍、高 $T$ 对称周期-2 证伪、有限角点 $T\le 5$ 证伪与锐利脆弱度定理**
   - **无周期假设全局 1 步（`SelfHealingObstructions.lean`）与全局 2 步（`TwoStepSelfHealing.lean`）1-比特自修复普遍不可能**：
     - 对**任意**格局（无空间/时间周期或有限支撑假设），全局 1 步或 **2 步** 1-比特双向自修复必迫使演化结果为全死真空（`no_1step_1bit_selfHealing_any_grid`, `no_2step_1bit_selfHealing_any_grid`）；
     - 1 步单向自修复精确二分：增点自修复静物活邻 $= 2$（斑马条纹）、删点自修复静物活邻 $= 3$（`2×2` 方块）。
   - **完全逐点局部、零对称零周期 `T = 2` 零出生不可能性与全周期静态坍缩（`AperiodicT2NoBirth.lean`）**：
     - 基于全 10 个 `D₄` 轨道纯内核 LRAT16 证书（`AperiodicT2NoBirthCertA..E`），在**零对称、零空间周期、零时间周期且不要求任何其他格点自愈**的前提下，证明单个格点 `p` 只要发生 `0 → 1` 出生跃迁（`step g p = false ∧ evolve g 2 p = true`）就绝不可能对 `p + [-2,2]²` 全部 25 个单格翻转实现 2 步自愈（`no_2step_aperiodic_birth_origin`, `no_2step_aperiodic_birth_cell`）；
     - 由此严格导出三大普适推论：**单格永久熄灭单调性**（`pointwise_2step_selfHealing_dead_stays_dead`）、**任意周期 $P \ge 1$ 逐点无振荡与静物坍缩定理**（`allPhase_pointwise_2step_selfHealing_periodic_cell_constant`, `allPhase_pointwise_2step_selfHealing_periodic_grid_is_stillLife`）、以及 **2 步逐点自愈扩张前沿不可能性定理**（`no_2step_pointwise_expanding_front`，有限种子外围死细胞永不可在维持逐点 2 步自愈的同时被攻占！），附非空性见证 `vacuum_satisfies_allPhase_pointwise_2step_selfHealing`。
   - **严格周期-2 双相非对称、`T = 3` 全平面锐度、`even-D₄` 中心零出生与高 $T$ 对称周期-2 纯内核 LRAT16 证伪（`Period2LRATHealing.lean`）**：
     - **纯解析 3 行定理**：任意偶中心 $D_4$ 格局中心死格绝不出生（`no_evenD4_center_birth`），且任意偶中心 $D_4$ 周期-2 格局中心 `2×2` 块绝不振荡（`no_evenD4_p2_center_oscillation`）；
     - 零对称、零空间周期的严格周期-2 活相单格与双相 2 步自愈不可能性（`no_2step_strict_p2_live_cell`, `no_2step_strict_p2_bothPhase_cell`, `no_2step_strict_p2_bothPhase_global` + 见证 `blinkerEndpointGrid_strict_p2_origin`）；
     - **`T = 2 → T = 3` 绝对锐度见证**：显式 23 细胞有限构型在原点呈 `(1, 0, 1, 1)` 轨迹，且对**全平面 $\mathbb{Z}^2$ 全部无穷多个单格翻转**均保持 `t = 3` 存活（`aperiodic_T3_1011_global_sharp`）；
     - **高 $T$ 对称周期-2 纯内核 LRAT16 证伪**：偶中心 $D_4$ 周期-2 在 $T = 5, R = 2$ 不可自愈（`no_5step_evenD4_p2_R2_selfHealing` + `evenD4BlockGrid_witness`）；奇中心 $D_4$ 周期-2 在 $T = 6, R = 1$（仅 6 个翻转！）不可自愈（`no_6step_oddD4_p2_R1_selfHealing`, `no_6step_oddD4_p2_R1_ball_selfHealing` + `oddD4TubGrid_witness`）。
   - **有限构型角点、1D 条带与偶对称 $D_4$ $T=3$ 自修复证伪（`FiniteCornerAndStripeHealing.lean`）**：
     - 任意非空有限静物均不能在 $T \le 5$ 步自修复（`no_nonempty_finite_stillLife_heal_le5`）；任意非空有限周期 2 振荡器均不能在双相位 $T \le 4$ 步自修复（`no_nonempty_finite_p2_bothPhase_heal_le4`）；
     - 任意一维条带不存在 $T=3$ 1-比特自修复（`no_3step_1bit_selfHealing_1D_stripe`）；任意 `7×7` 构型均不能 1 步屏蔽任意外部扰动（`no_7x7_to_5x5_T1_any_exterior`）；偶对称 $D_4$ 格局在 $T=3, R=2$ 不存在非空自修复（`no_3step_evenD4_R2_selfHealing`）。
   - **无周期假设全局静物与周期 2 振荡器密度上界及锐利脆弱度定律（`StillLifeDischarging.lean`, `Period2Discharging.lean`, `PolycrystallineDefectEnergy.lean`）**：
     - Elkies 全局静物最大密度 $\rho(S) \le 1/2$、精确 Fubini 灵敏度恒等式与 `VVB` 半平面唯一延拓刚性；
     - 全局静物锐利 1 步与 2 步脆弱度 $\phi_1(S) \ge \rho(S)$、$\phi_2(S) \ge \rho(S)$（`HZ`/`HBrick` 精确取等）；
     - 无周期假设全局周期 2 振荡器密度上界 $\rho_{\text{avg}}^{(p_2)} \le 16/31$ 与锐利 1 步脆弱度 $\phi_1^{(p_2)} \ge \rho_{\text{avg}}^{(p_2)}$。
5. **低密度 $p\to 0$ 与高密度 $p\to 1$ 全平面精确簇分类、随机汤遍历理论与纯内核 LRAT16 引擎（`SmallPClusterExpansion.lean`, `HoleClusterRigidity.lean`, `RandomSoupErgodic.lean`, `SwarBitboard.lean`, `SwarTriBitboard.lean`, `PureKernelLRAT.lean`, `PureKernelLRAT16.lean`, `PureKernelLRAT16Bounded.lean`）**
   - **低密度 $p \to 0$ 全平面 $|L| \le 4$ 集群精确灰烬分类（`SmallPClusterExpansion.lean`）**：在全平面 $\mathbb{Z}^2$（零包围盒、零连通性、零对称假设）下严格证明：$|L| \le 2$ 在 1 步全灭（`atMost2_dies_step1`），全部 $|L| \le 4$ 构型至迟在统一时刻 $T = 11$ 锁相为周期 $\le 2$（`every_atMost4_period2_ge11`）且最终灰烬精确落入 10 种已知灰烬形态（`every_atMost4_exact_ash_classification`）；而 $|L| = 5$ 滑翔机首次实现无界逃逸（`glider5_escapes_sharp`，精确锐利阈值！）；
   - **高密度 $p\to 1$ 空洞聚类刚性（`HoleClusterRigidity.lean`）**：奇对称 $D_4$ 中心永死（`odd_D4_dead_center_forever`）；全活背景中全部 $|H| \le 9$ 空洞聚类终生有界且最终周期 $\le 2$，而 $|H| = 10$ 首次产生无界逃逸滑翔机（`holes10_glider_unbounded`，阈值绝对锐利！）；
   - **随机汤遍历理论升级（`RandomSoupErgodic.lean`）**：真空 0-1 律、单晶/多晶零密度晶界周期晶体零概率、遍历对偶三角，以及 Ring-20 / Halo-12 局部去相关反黑洞判据；
   - **纯内核验证基础设施**：SWAR 2D 二值/三值位板引擎（`SwarBitboard.lean`, `SwarTriBitboard.lean`）、通用零-Tseitin 纯内核 LRAT 引擎（`PureKernelLRAT.lean`）与高速严格 16 叉树 LRAT16 界盒引擎（`PureKernelLRAT16.lean`, `PureKernelLRAT16Bounded.lean`，`verifyZeroTseitinLRAT16_sound_box`）。

### （B）独立计算与零-SAT-信任外部验证最新进展（非 Lean 内核依赖，持续形式化入库中）

> **严格声明**：以下结果均由独立 C++ / Python / SAT 验证器在本地完成，**尚未全部导入 Lean 4 内核**，故严格列于本节，不计入 287 条 Lean 已证定理。

1. **锐利全局静物 3 步与 4 步脆弱度四连冠 $\phi_1, \phi_2, \phi_3, \phi_4(S) \ge 1 \cdot \rho(S)$（100% 独立零-SAT-信任验毕！）**：
   - `T = 3`：`DENOM = 4`、`51` 个 `F₃`-感知 $2\times 3$ 边流权重、`75` 棵纯 Kleene 决策树（`59,661` 叶）；
   - **`T = 4`（最新突破）**：`DENOM = 24`、`302` 个 `F₄`-感知 $2\times 3$ 边流权重、`236` 项 `K = 11` CaDiCaL UNSAT 义务，穷举验毕全部 $132,608$ 局部配置，补全 $T \in \{1, 2, 3, 4\}$ 精确 $c = 1$ 锐利四连冠！
2. **全局无周期 $p_2$ 密度上界新纪录与 $p_2$ 2 步脆弱度跃升（100% 独立零-SAT-信任精确 `int64` 验毕！）**：
   - 全局无周期 $p_2$ 密度上界由 $0.507033$ 进一步压至 **`67,937,817 / 134,217,728 ≈ 0.50617618`**（独立 `int64` 逐一验毕全部 **`221,881,719`** 个 $5\times 5$ $p_2$ 窗口）；
   - 全局 $p_2$ 2 步脆弱度由 $11/14 \approx 0.7857$ 打破至 **`φ₂^(p₂)(G) ≥ 116,655 / 131,072 ≈ 0.890007 · ρ_avg(G)`**（严格 $> 8/9$，夹逼于 `[0.890007, 0.934567]`）；另获紧凑全局 $p_3$ Elkies $\rho_{\text{avg}}^{(p_3)} \le 1/2$（`D=24`）及严格亏缺 $1/192$（`D=64`）。
3. **高阶自修复琼脂与奇偶重入发现（均已独立零信任验毕）**：
   - **奇偶重入现象（`odd-D₄ p2 R = 1` 仅 6 翻转）**：`T = 6` UNSAT（已入 Lean）、**`T = 7` UNSAT + `340.3 KB` 零-Tseitin LRAT**、`T = 8` SAT、**`T = 9` 再次 UNSAT**；
   - 非周期 `T = 3` 单格 8/8 轨道全部完结，并构造全局严格 $p_2$ `2×2` 斑块在 $T = 3, R = 3$（全平面 $\forall e \in \mathbb{Z}^2$ 64 翻转）的显式自愈见证；`even-D₄ p2 T = 10, R = 2` 显式见证（`25/25 R=2` 通过，`11/24 R=3` 失败）。
4. **全空间组合湮灭、`7×7` 零缺口缝证明、无条件正交半平面稀疏剥离与 `VVB` 矩形清零**：
   - **`H64v6`（`309,499` 见证）**：通过带权鸽笼 + 512 完备穷举捕获并修复 9 枚 `1/30B` 级罕见漏网核，在 **4 条完整 `2^{36}` 接缝（`274.9B` 个 `7×7` 格局）上达成零缺口 `0` 失败**，双轴带权覆盖率达 `99.9980%`；发现任意大 `N×N → (N-2)×(N-2)` 边带半群在 `N₀ = 10` 的锐利锥混合相变（`N = 11..13` 100% 闭合）；
   - **单 `t = 0` 有限外部清零**：`5×5` 严格 $L_\infty \ge 5$ 可投递飞船库（`100,000/100,000` 零遗漏）；`11×11`、`14×14` Pitch-3（`|E|=88 < |P|=100, T=8`）与全部 `15×15` 高密度方块/蜂巢/浴盆/空心壳/洋葱阵列 **`21/21` 单 `t=0` 外部 6–10 步全灭**；
   - **无条件无限长正交半平面 $T = 2$ 稀疏边界剥离**（`y ≤ -1` 全死且 `y = 0` 无 `'111'`，`25,358` 态 `L = 1` 确定性 FST 池 `474 KB` 证书，准备形式化进 Lean 4）；
   - **`VVB(M, 40)`（$\forall M \ge 1$，常数 `T = 2,214`，28 滑翔机）与 `VVB(26, N)`（$\forall N \ge 1$）无碎片通用全灭**；
   - **稀薄随机汤精确反应代数与扩张器淬灭**：全部 10 种小灰烬 `Glider + Ash` 精确反应表（`0` 未定态：`Block μ = 0`、`Blinker μ = 7/12`，精确小 $p$ 分支比 `μ_eff(p) = 7/36 + (4331/432)p + O(p²)`）；`p30` Gosper 滑翔机枪遭遇单 Blinker 精确概率为 `2/3` 清除、`1/4` 永久阻塞、`1/12` 反火毁枪；无限平面 $\mathbb{Z}^2$ 滑动窗口上 **`280/280 (100%)` 开关引擎（`BLSE`, `GPSE`, `Noah's Ark`）服从精确泊松指数淬灭 `S(L) ~ exp(-c p³ L)`**！

### （C）尚未解决的五大原始开放目标

1. 一般任意尺寸（高 $\ge 4$、宽 $\ge 4$、对角宽 $\ge 4$）有限**黑洞模式（$B$）**存在性；
2. 一般任意尺寸有限**超稳定构型（$S$）**存在性；
3. i.i.d. $\text{Bernoulli}(p)$ 随机汤自发灭绝概率究竟为 **0** 还是 **1**；
4. 允许**正密度 Voronoi 晶界网**的多晶泡沫 IceNine 存在性；
5. 任意有限步 $T_{\text{heal}} \ge 3$ 自修复、持续扩张的 Dave Greene 原始 IceNine 存在性。

详尽数学导览请参阅 [docs/PROOF_OVERVIEW.md](docs/PROOF_OVERVIEW.md)，持续研究日志与受阻路线审计请参阅 [docs/RESEARCH_LOG.md](docs/RESEARCH_LOG.md)。

---

## 二、目录结构（36 个主模块 / 68 个库文件 / 287 条核心定理）

```text
IceNine/
├── LICENSE                                  # MIT 开源许可证
├── README.md                                # 中文项目总览（本文件）
├── lean-toolchain                           # 锁定 Lean 4 工具链版本 (v4.37.1)
├── lakefile.toml                            # Lake 构建配置
├── IceNineLife.lean                         # 库根模块入口（导入全部 36 个主模块）
├── VerifyAxioms.lean                        # 全部 287 条核心定理的 #print axioms 审计脚本
├── docs/
│   ├── PROOF_OVERVIEW.md                    # 中文详细数学导览与形式化证明总览
│   └── RESEARCH_LOG.md                      # 自主研究日志、计算实验与死胡同审计
├── IceNineLife/
│   ├── GameOfLife.lean                      # 标准 B3/S23 生命游戏模型与基本引理
│   ├── Symmetry.lean                        # 8 元二面体群 D₄ 及其 B3/S23 等变性
│   ├── Tiling.lean                          # 有限种子、IceNine 定义与 M×M 周期平铺
│   ├── IceNine.lean                         # 对抗性单晶 IceNine 不存在主定理与推论
│   ├── BlackHoleSuperstable.lean            # 黑洞模式与超稳定构型互斥定理
│   ├── Density.lean                         # ℤ² 有限盒计数、渐近零密度与正下密度理论
│   ├── DefectIceNine.lean                   # 有限缺陷与零密度稀疏缺陷 IceNine 不存在性
│   ├── Polycrystalline.lean                 # 多晶晶界、准晶体晶粒上界、Ω(1/(M·L)) 下界与互斥性
│   ├── BlackHoleObstructions.lean           # 黑洞模式 7 大结构阻碍定理（四族宽≤3 防火墙、Baire 纲等）
│   ├── DeadCoreAndObliteration.lean         # B/D/R/S 逻辑分离、5 细胞滑翔机、四族宽≤1 1 步盲湮灭
│   ├── Height2Annihilation.lean             # 高度/宽度≤2 的 83 态 NFA 2 步全平面湮灭
│   ├── Diag2Annihilation.lean               # 45° 主/反对角宽≤2 的周期 2 1 步盲湮灭
│   ├── SharpObstructions.lean               # P=7 c/2 锐利行波、全活方盒地平线、3×3 可控、重燃原理
│   ├── FiniteSupportCaps.lean               # H=2 单步下界、Pitch-3 角删失稳、H=1 真有限支撑端帽
│   ├── SelfHealingObstructions.lean         # 无周期假设 1 步 1-比特自修复二分分类
│   ├── Pitch4LatticeAnnihilation.lean       # 任意二维 n×m Pitch-4 方块阵列有限支撑滑翔机湮灭
│   ├── RandomSoupErgodic.lean               # Borel 可测性、真空 0-1 律、多晶零概率、遍历对偶三角与 Halo-12 判据
│   ├── Pitch3FiniteAnnihilation.lean        # 15×15 25 方块 Pitch-3 阵列双滑翔机 88 步真有限支撑全灭
│   ├── SparseAshAndClusters.lean (+Traces)  # 任意稀疏方块云全灭与 |L|≤4 / |H|≤7 小聚类分类
│   ├── Pitch3UniversalAnnihilation.lean     # 任意二维 n×m Pitch-3 方块阵列通用真有限支撑全灭
│   ├── TwoStepSelfHealing.lean (+Cert/Engine/CheckA..D)  # 无周期假设全局 2 步自修复普遍不可能与 T=3 见证
│   ├── StillLifeDischarging.lean            # Elkies 静物最大密度 1/2、锐利 φ₁≥ρ、Fubini 恒等式与 VVB 刚性
│   ├── SwarBitboard.lean                    # 纯内核 SWAR 2D 二值位板演化引擎
│   ├── SwarTriBitboard.lean                 # 纯内核 SWAR 2D 三值 Kleene 位板演化引擎
│   ├── FiniteCornerAndStripeHealing.lean (+Cert/Engine/CheckA..D) # 有限角点 T≤5/T≤4、1D 条带 T=3 与偶 D₄ T=3
│   ├── HoleClusterRigidity.lean             # 奇 D₄ 中心永死与 p→1 空洞聚类 |H|≤9 有界 vs |H|=10 逃逸滑翔机
│   ├── Diag3UniversalAnnihilation.lean (+Cert) # 45° 半平面 T=1 无条件剥离、全族对角宽≤3 通用全灭与正交分离
│   ├── Period2Discharging.lean (+Cert/CheckA..D) # 无周期全局 p₂ 密度上界 16/31 与锐利 φ₁^(p₂)≥ρ_avg
│   ├── PolycrystallineDefectEnergy.lean (+Cert/CheckA..D) # 10·ρ+ρ_GB≤5（Pitch-3 锐利）与无周期锐利 φ₂(S)≥ρ(S)
│   ├── PureKernelLRAT.lean                  # 通用零-Tseitin 纯内核 LRAT/RUP 形式化验证引擎
│   ├── PureKernelLRAT16.lean (+Bounded)     # 严格 16 叉树 T16_4 纯内核 LRAT16 引擎与界盒验证接口
│   ├── AperiodicT2NoBirth.lean (+Base/CertA..E) # 零对称零周期 T=2 零出生逐点自愈不可能、全周期静态坍缩与扩张前沿障碍
│   ├── Period2LRATHealing.lean (+EvenD4T5/OddD4T6 Cert) # 偶 D₄ 零出生、严格 p₂ 双相、T=3 锐度与高 T 对称 p₂ LRAT 证伪
│   ├── SmallPClusterExpansion.lean          # 全平面 p→0 低密度 |L|≤4 集群精确 10 灰烬分类、T=11 锁相与 |L|=5 滑翔机锐度
│   └── HalfPlaneControlAndErosion.lean      # 任意半平面 2 步普遍可控、任意抽象域 v≥c/2 侵蚀与 M_{2×2} 角点光速 v=c 侵蚀
└── .github/workflows/
    └── lean_action_ci.yml                   # GitHub Actions 自动编译与公理审计工作流
```

---

## 三、本地复现与公理审计

```bash
git clone https://github.com/JDK8u341/IceNine.git
cd IceNine
lake clean && lake build
lake env lean VerifyAxioms.lean
grep -En '\b(sorry|axiom|admit|native_decide|unsafe|implemented_by|extern)\b' IceNineLife.lean IceNineLife/*.lean
```

预期全部 **287 条核心定理** 仅依赖 Lean 4 内核标准公理（`[propext, Classical.choice, Quot.sound]` 及其子集），且禁用关键字扫描为零匹配。

---

## 四、开源协议

本项目采用 [MIT License](LICENSE) 开源许可协议。