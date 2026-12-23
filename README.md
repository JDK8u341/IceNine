# IceNine：康威生命游戏（B3/S23）中 IceNine、多晶晶界缺陷、黑洞/超稳定阻碍、自修复分类与随机汤遍历理论的 Lean 4 形式化研究

本项目使用 **Lean 4**（`v4.37.1`，纯核心库、零外部依赖）对标准康威生命游戏（Conway's Game of Life，规则 `B3/S23`，定义在无限二维格点 $\mathbb{Z}^2$ 上）中的五大核心难题——**IceNine 存在性**、**Dave Greene 式多晶晶界与自修复晶体**、**对抗性黑洞模式（Black Hole Pattern）**、**超稳定构型（Superstable Pattern）** 与 **随机汤（Random-Soup）遍历理论**——开展持续原创数学研究与严格形式化证明。

- **零 `sorry`**：全部 **30 个主模块（54 个库文件）、240 条核心定理** 均由 Lean 4 内核完整验证通过；
- **零自定义公理 / 零 `native_decide`**：全部 240 条核心定理均经 [VerifyAxioms.lean](VerifyAxioms.lean) 内核公理审计，仅依赖 Lean 4 标准基础公理（`[propext, Classical.choice, Quot.sound]` 及其子集），零 `Lean.ofReduceBool`、零 `trustCompiler`；
- **零 Mathlib 依赖**：纯 Lean 4 核心库构建（含自研纯内核 SWAR 2D 二值/三值位板引擎与零-Tseitin 纯内核 LRAT/RUP 验证器），GitHub Actions 自动全量编译与公理审计可复现；
- **严格区分证据层级**：文档明确区分【Lean 4 内核形式化证明】、【独立零-SAT-信任程序验证】、【SAT/穷举计算实验】与【尚未解决的开放问题】，绝不将单向蕴含包装为等价定理。

---

## 一、研究结论全景（严格区分“已证”与“未解”）

### （A）已严格形式化证明的定理（Lean 4，30 主模块 / 54 文件 / 240 条核心定理，零 `sorry`）

1. **对抗性单晶 IceNine 不存在性与黑洞/超稳定互斥（`IceNine.lean`, `BlackHoleSuperstable.lean`）**
   - 即使允许随外部背景 $c$ 任意变化的空间平移 $v \in \mathbb{Z}^2$、$D_4$ 旋转/镜像与双向整数时间偏移 $\phi_2 - \phi_1 \in \mathbb{Z}$，**任何非消亡目标轨迹 $A$** 均不存在对抗性 IceNine；任何对抗性 IceNine 必退化为对抗性黑洞模式；
   - 黑洞模式与一般超稳定构型、受保护格超稳定构型及窗口超稳定构型均严格互斥。
2. **允许永久缺陷、晶界与错位的多晶对抗性 IceNine 及多晶缺陷能量（`Density.lean`, `DefectIceNine.lean`, `Polycrystalline.lean`, `PolycrystallineDefectEnergy.lean`）**
   - 有限缺陷无法产生无限非消亡晶体/准晶体；渐近零密度缺陷迫使目标非消亡集渐近密度为 $0$；
   - 允许无穷多晶畴 + 零密度永久晶界时，任何严格非周期准晶体与非空空间周期晶体/琼脂均不存在多晶 IceNine；
   - **正密度 Voronoi 多晶泡沫定量限制**：周期平铺 `tiledGrid R M` 上任意无缺陷单晶块半径严格小于 $M + L$，缺陷+晶界具有紧致线性下界 $\Omega(1/(M\cdot L))$（`quasicrystal_tiling_linear_defect_density_lower_bound`）；正密度多晶泡沫仍与黑洞模式严格互斥；
   - **全局静物多晶晶界缺陷能量定律（`stillLife_defect_energy_3x3_box`, `stillLife_defect_energy_no_density_gt`）**：对**任意**静物（无任何周期性假设），恒有 $10\,\rho(S) + \rho_{\text{GB}}^{(3\times 3)}(S) \le 5$（即正密度晶界缺陷强制严格密度亏缺 $\rho(S) \le \tfrac{1}{2} - \tfrac{1}{10}\,\rho_{\text{GB}}^{(3\times 3)}(S)$），且由 Pitch-3 方块晶格（`pitch3BlocksGrid_sharp_defect_energy`，$\rho=4/9,\,\rho_{\text{GB}}=5/9$）**精确取等、常数 $1/10$ 绝对锐利**！
3. **黑洞（$B$）/ 永久死核（$D$）/ 可重燃（$R$）/ 超稳定（$S$）精确逻辑分离与大族通用有限支撑全灭**
   - **精确逻辑分离（`BlackHoleObstructions.lean`, `DeadCoreAndObliteration.lean`）**：$B \implies D$（Baire 纲）、$R \iff \neg D$、$R \implies \neg B$ 为单向充分条件；反方向 $D \not\Rightarrow B$ 已通过一般各向同性元胞自动机 `toyRule`、空心盾牌与 `P=3` 无镜像人字墙严格分离；
   - **四族宽 $\le 3$ 无黑洞 + 45° 对角宽 $\le 3$ 与正交宽 $\le 2$ 全面排除 $S, D, B$**：
     - 高度/宽度 $\le 3$：15 态周期 3 防火墙排除全部黑洞（`no_height3_blackHole_pattern`, `no_width3_blackHole_pattern`）；
     - 高度/宽度 $\le 2$：83 态极小 NFA **2 步全平面湮灭**（`exists_height2_twoStep_annihilator`）+ $T=1$ 不可能（`height2_T1_impossible`，时间最优）；高度 $\le 1$ 具有**真有限支撑 1 步盲端帽**（`FiniteSupportCaps.lean`）；
     - **45° 主/反对角宽 $\le 3$ 真有限支撑通用湮灭（`Diag3UniversalAnnihilation.lean`）**：证明**无条件 45° 对角半平面 $T=1$ 剥离定理**（`universal_diagHalfPlane_T1_peel`），推出**任意长 45° 主/反对角宽 $\le 3$ 有限构型均存在真有限支撑全灭器**（全面排除其为超稳定、永久死核与黑洞），并与**正交半平面 $T=1$ 剥离不可能**（`no_orth_halfplane_T1_peeler`）形成严格几何分离！
   - **高密度二维方块阵列与稀疏灰烬云的真有限支撑全灭（`Pitch4LatticeAnnihilation.lean`, `Pitch3FiniteAnnihilation.lean`, `Pitch3UniversalAnnihilation.lean`, `SparseAshAndClusters.lean`）**：
     - 攻克任意 $n\times m$ **Pitch-4 方块阵列**（8 步单滑翔机逐块剥离）、**任意稀疏方块云**（`any_sparse_block_cloud_finiteSupport_annihilable`）、**`15×15` 25 方块 Pitch-3 阵列**（双滑翔机 88 步链式反应全灭），并彻底攻克**任意二维 $n\times m$ Pitch-3 方块阵列**（`pitch3_rect_array_finiteSupport_annihilable`，任意大高宽的真有限支撑通用全灭！），从而全数排除其为超稳定构型、永久死核与黑洞模式！
4. **Dave Greene 自修复晶体：无周期假设 $T=1, 2$ 普遍证伪、有限构型 $T \le 5$ 角点证伪、对称 $T=3$ 证伪与锐利脆弱度定理**
   - **无周期假设全局 1 步（`SelfHealingObstructions.lean`）与 2 步（`TwoStepSelfHealing.lean`）1-比特自修复普遍不可能**：
     - 对**任意**格局（无空间/时间周期或有限支撑假设），全局 1 步或 **2 步** 1-比特双向自修复必迫使演化结果为全死真空（`no_1step_1bit_selfHealing_any_grid`, `no_2step_1bit_selfHealing_any_grid`），直接排除一切非空静物与任意周期 $P\ge 1$ 振荡器；
     - 1 步单向自修复精确二分：增点自修复静物活邻 $= 2$（斑马条纹）、删点自修复静物活邻 $= 3$（`2×2` 方块）；
     - 构造显式 $T=3$ 49 翻转原点与双格见证（`t3_49flip_origin_witness_exists`, `t3_2cell_global_witness_exists`），证明纯局部原点/双格测试在 $T=3$ 处精确失效。
   - **有限构型角点、1D 条带与偶对称 $D_4$ 自修复证伪（`FiniteCornerAndStripeHealing.lean`）**：
     - 任意非空有限静物均不能在 $T \le 5$ 步自修复（`no_nonempty_finite_stillLife_heal_le5`）；任意非空有限周期 2 振荡器均不能在双相位 $T \le 4$ 步自修复（`no_nonempty_finite_p2_bothPhase_heal_le4`）；
     - 任意一维条带不存在 $T=3$ 1-比特自修复（`no_3step_1bit_selfHealing_1D_stripe`）；任意 `7×7` 构型均不能 1 步屏蔽任意外部扰动（`no_7x7_to_5x5_T1_any_exterior`）；
     - 偶对称 $D_4$ 格局在 $T=3, R=2$ 不存在非空自修复（`no_3step_evenD4_R2_selfHealing` + 非空性见证 `evenD4_live_g3_nontrivial`）。
   - **无周期假设全局静物与周期 2 振荡器密度上界及锐利脆弱度定律（`StillLifeDischarging.lean`, `Period2Discharging.lean`, `PolycrystallineDefectEnergy.lean`）**：
     - Elkies 全局静物最大密度 $\rho(S) \le 1/2$（`stillLife_density_le_half_box`）、精确 Fubini 灵敏度恒等式（`stillLife_fubini_sensitivity_box`）与 `VVB` 半平面唯一延拓刚性（`vvb_halfplane_unique_continuation`）；
     - **全局静物锐利 1 步与 2 步脆弱度定理**：对任意静物（无周期假设），$\phi_1(S) \ge \rho(S)$（`stillLife_fragile1_ge_live_box`）且 **$\phi_2(S) \ge \rho(S)$**（`stillLife_fragile2_ge_live_box`），均由斑马条纹 `HZ` 与砖墙 `HBrick` 精确取等；
     - **全局无周期假设周期 2 振荡器密度上界 $\rho_{\text{avg}}^{(p_2)} \le 16/31$**（`p2_density_le_16_31_box`）与 **锐利 1 步脆弱度 $\phi_1^{(p_2)} \ge \rho_{\text{avg}}^{(p_2)}$**（`p2_fragile1_ge_avg_live_box`）。
5. **空洞聚类刚性、随机汤遍历理论与纯内核验证引擎（`HoleClusterRigidity.lean`, `RandomSoupErgodic.lean`, `SwarBitboard.lean`, `SwarTriBitboard.lean`, `PureKernelLRAT.lean`）**
   - **高密度 $p\to 1$ 空洞聚类刚性（`HoleClusterRigidity.lean`）**：证明奇对称 $D_4$ 中心永死（`odd_D4_dead_center_forever`），并完成全活背景中全部 $|H| \le 9$ 空洞聚类的严格分类（$|H| \le 9$ 全部有界且最终周期 $\le 2$，而 $|H| = 10$ 首次产生无界逃逸滑翔机 `holes10_glider_unbounded`，阈值绝对锐利！）；低密度稀疏聚类 $|L| \le 4$ 全部有界且最终周期 $\le 2$（`pop_le4_bounded_and_eventually_p2`）；
   - **随机汤遍历理论升级（`RandomSoupErgodic.lean`）**：真空 0-1 律、单晶/多晶零密度晶界周期晶体零概率、遍历对偶三角，以及全新的 **Ring-20 / Halo-12 局部去相关反黑洞判据**（`summable_activity_refutes_blackHole`, `limsup_density_pos_refutes_blackHole`, `decorrelated_halo12_refutes_blackHole`）；
   - **纯内核验证基础设施**：自研纯 Lean 4 核心库 SWAR 2D 二值/三值位板演化引擎（`SwarBitboard.lean`, `SwarTriBitboard.lean`）与通用**零-Tseitin 纯内核 LRAT/RUP 验证器**（`PureKernelLRAT.lean`，`verifyZeroTseitinLRAT_sound`）。

### （B）独立计算与零-SAT-信任外部验证最新进展（非 Lean 内核依赖，持续形式化入库中）

> **严格声明**：以下结果均由独立 C++ / Python / SAT 验证器在本地完成，**尚未全部导入 Lean 4 内核**，故严格列于本节，不计入 240 条 Lean 已证定理。

1. **锐利全局静物 3 步脆弱度 $\phi_3(S) \ge 1 \cdot \rho(S)$（100% 独立零-SAT-信任纯 Python 验毕！）**：利用条件化于 `(strip_S, strip_F₃)` 的 $2\times 3$ 零和边流（`DENOM = 4`，仅 `51` 个 $[-4,4]$ 非零整数权重）+ `75` 棵纯 Kleene 传播决策树（`59,661` 叶），穷举验毕全部 $259 \times 512 = 132,608$ 种活/死局部配置，补全 $T \in \{1,2,3\}$ 精确 $c=1$ 锐利三部曲（准备作为下一模块形式化进 Lean 4）。
2. **全局无周期 $p_2$ 密度上界压至 $531,663/1,048,576 \approx 0.507033 < 30/59 < 51/100$（100% 独立零-SAT-信任精确 `int64` 验毕！）**：证明纯 $5\times 5$ 象限势的精确强对偶壁垒为 $30/59 \approx 0.508475$，并通过 $4\times 5 + 5\times 4$ 稀疏边带提升打破该壁垒，逐一核验全部 $10,159,773$ 个 $4\times 4$ 窗口与 $151,028,103$ 个 $5\times 5$ $p_2$ 窗口；同时获得紧凑全局 $p_3$ Elkies $\rho_{\text{avg}}^{(p_3)} \le 1/2$（`D=24`）及严格亏缺 $1/192$（`D=64`）证书。
3. **高阶自修复琼脂零-Tseitin LRAT 证书族（均已独立零信任验毕）**：
   - **零对称单格严格 $p_2$ 相位非对称定理**：对任意全局 $p_2$ 琼脂（零对称、零空间周期！），活相振荡格在 $T=2$ 下无解（`245 KB` LRAT 证书，死相有解，故不存在双相 2 步自修复严格 $p_2$ 琼脂）；
   - 零对称一般 $p_2$ 在 $Q = +5$ 处 $T=2$ 无解；零对称 $p_1$ 静物在 $T=3, Q=3\times 3, R=1$（25 翻转）与 $Q=2\times 2, R=2$ 处无解；
   - 多个对称高 $T$（$T=4..7$）LRAT 证书（最小仅 `63 KB`：`even-D₄ p2 T=5`），正在接入 `PureKernelLRAT.lean` 完成纯内核 `rfl` 认证。
4. **全空间小尺寸与半平面剥离验证**：
   - 全部 $2^{16}$ 个 `4×4` 构型 100% 有限支撑全灭；全部 $2^{25}$ 个 `5×5` 核（`T=4` 无强制 0/1）与 $4,211,744$ 个 $D_4$-规范 `5×5` 真空普查（7,817/7,817 存活/逃逸/长寿模式 100% 远场可灭）；`7×7` 零坏缝组合势 `H64v2`（`0/4,096` 坏缝、`0/16,777,216` 精确零、`1,000,000/1,000,000` 实测通过）；
   - 无条件无限长正交半平面 $T=2$ 稀疏边界剥离（`y≤-1` 空且 `y=0` 无 `111`，`16,309` 原生态闭反链 `939 KB` 证书）；
   - `VVB` 垂直半平面 $T_p \le 6$ 刚性、光速 $c=1$ 垂直燃烧波 `VVB → EMPTY`（`HEAD6`）与 `VVB → HZ`（单反相行 `..##`）及一维 Rule-22 精确等价；
   - $p\to 1$（$|H|=10$ 精确得 $3,184\,\varepsilon^{10}$ 滑翔机/格）与 $p\to 0$（$|L|\le 5$ 精确集群展开，$R_0^{\text{eff}} = 7/36 + O(p)$），且全部工程扩张器（含二次增长 `Max Spacefiller`、`BLSE`、`TRUE_GPSE`、`NoahsArk`、`Pufferfish`）在稀薄 Blinker 气体中均 100% 淬灭。

### （C）尚未解决的五大原始开放目标

1. 一般任意尺寸（高 $\ge 4$、宽 $\ge 4$、对角宽 $\ge 4$）有限**黑洞模式（$B$）**存在性；
2. 一般任意尺寸有限**超稳定构型（$S$）**存在性；
3. i.i.d. $\text{Bernoulli}(p)$ 随机汤自发灭绝概率究竟为 **0** 还是 **1**；
4. 允许**正密度 Voronoi 晶界网**的多晶泡沫 IceNine 存在性；
5. 任意有限步 $T_{\text{heal}} \ge 3$ 自修复、持续扩张的 Dave Greene 原始 IceNine 存在性。

详尽数学导览请参阅 [docs/PROOF_OVERVIEW.md](docs/PROOF_OVERVIEW.md)，持续研究日志与受阻路线审计请参阅 [docs/RESEARCH_LOG.md](docs/RESEARCH_LOG.md)。

---

## 二、目录结构（30 个主模块 / 54 个库文件 / 240 条核心定理）

```text
IceNine/
├── LICENSE                                  # MIT 开源许可证
├── README.md                                # 中文项目总览（本文件）
├── lean-toolchain                           # 锁定 Lean 4 工具链版本 (v4.37.1)
├── lakefile.toml                            # Lake 构建配置
├── IceNineLife.lean                         # 库根模块入口（导入全部 30 个主模块）
├── VerifyAxioms.lean                        # 全部 240 条核心定理的 #print axioms 审计脚本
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
│   └── PureKernelLRAT.lean                  # 通用零-Tseitin 纯内核 LRAT/RUP 形式化验证引擎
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

预期全部 **240 条核心定理** 仅依赖 Lean 4 标准公理（`[propext, Classical.choice, Quot.sound]` 及其子集），且禁用关键字扫描为零匹配。

---

## 四、开源协议

本项目采用 [MIT License](LICENSE) 开源许可协议。