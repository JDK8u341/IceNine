# 详细研究导览、形式化证明与开放边界报告

本文档为 [IceNine](../README.md) 仓库中全部 **36 个 Lean 4 形式化主模块（68 个库文件，287 条核心定理）** 与配套原创计算研究的中文数学总览，完整呈现：
1. 全部已严格形式化证明的 25 组核心定理及证明逻辑；
2. 独立零-SAT-信任验证证书与原创计算实验（`φ₃/φ₄ ≥ ρ`、`p₂` 密度新纪录 `0.506176`、`φ₂^(p₂) ≥ 0.890007·ρ_avg`、`H64v6` 4 条全 `2^{36}` 缝零缺口认证、正交半平面 `T=2` 无 `'111'` 稀疏剥离、`VVB` 矩形清零、随机汤精确反应代数与 `280/280` 无限平面 Switch Engine 淬灭）；
3. 面对五大核心开放问题时各条攻击路线的具体数学障碍，以及距离完全解决所欠缺的精确引理（详见持续更新的 [RESEARCH_LOG.md](RESEARCH_LOG.md)）。

---

## 一、标准康威生命游戏（B3/S23）基础模型（Modules 1–3）

见 [GameOfLife.lean](../IceNineLife/GameOfLife.lean)、[Symmetry.lean](../IceNineLife/Symmetry.lean) 与 [Tiling.lean](../IceNineLife/Tiling.lean)：
- 定义 `Coord := Int × Int`、`Grid := Coord → Bool`、`Trajectory := Nat → Grid` 及标准 `B3/S23` 演化 `step`、`evolve`；
- 形式化平移交换性 `evolve_translate`、8 元二面体群 $D_4$ 等变性 `D4.step_d4_equivariant` 与一致邻域熄灭引理 `step_uniform_neighborhood`（全死或全活 $3\times 3$ 邻域下一步必死）。

---

## 二、对抗性单晶与多晶晶界 IceNine、多晶缺陷能量（Modules 4–8, 29）

1. **对抗性单晶 IceNine 不存在性（[IceNine.lean](../IceNineLife/IceNine.lean), [BlackHoleSuperstable.lean](../IceNineLife/BlackHoleSuperstable.lean)）**：通过互质周期 $M_1 = 2R+1, M_2 = 2R+2$ 周期平铺迫使任意非消亡单晶目标退化为全死真空；严格证明对抗性黑洞模式与三类超稳定构型互斥。
2. **有限/零密度缺陷与多晶 Voronoi 晶界定量限制（[Density.lean](../IceNineLife/Density.lean), [DefectIceNine.lean](../IceNineLife/DefectIceNine.lean), [Polycrystalline.lean](../IceNineLife/Polycrystalline.lean)）**：
   - 有限缺陷与渐近零密度缺陷均迫使目标非消亡集渐近密度为 $0$；
   - 允许无穷多晶畴与零密度永久晶界时，任何严格非周期准晶体与非空空间周期晶体/琼脂均不存在多晶 IceNine；
   - 即使允许正密度 Voronoi 晶界网，周期平铺上的无缺陷单晶块半径严格 $< M + L$，且缺陷+晶界满足紧致线性密度下界 $\Omega(1/(M\cdot L))$（`quasicrystal_tiling_linear_defect_density_lower_bound`）。
3. **全局静物多晶晶界缺陷能量定律（[PolycrystallineDefectEnergy.lean](../IceNineLife/PolycrystallineDefectEnergy.lean)）**：
   - 在无任何空间周期性假设下，基于 $3\times 3$ 紧致 Elkies 集合 $E_{\text{SL}}^{(3\times 3)}$ 与零和 $2\times 3$ 条带流，证明任意静物在任意 $B_N$ 盒上均满足
     $$10\,|S \cap B_N| + |D_{\text{GB}}^{(3\times 3)} \cap B_N| \le 5\,(2N+1)^2 + 10\,(2N+1)$$
     （`stillLife_defect_energy_3x3_box`），从而任何正密度晶界缺陷强制严格密度亏缺 $\rho(S) \le \tfrac{1}{2} - \tfrac{1}{10}\,\rho_{\text{GB}}^{(3\times 3)}(S)$（`stillLife_defect_energy_no_density_gt`）；
   - 由 Pitch-3 方块晶格（`pitch3BlocksGrid_sharp_defect_energy`，$\rho = 4/9,\,\rho_{\text{GB}} = 5/9$）精确取等，证明常数 $1/10$ 绝对锐利。

---

## 三、对抗性黑洞/死核/可重燃/超稳定逻辑结构、半平面可控性/关联抽象域障碍与大族通用湮灭（Modules 9–14, 16, 18–20, 27, 36）

1. **精确逻辑分离与结构阻碍（[BlackHoleObstructions.lean](../IceNineLife/BlackHoleObstructions.lean), [DeadCoreAndObliteration.lean](../IceNineLife/DeadCoreAndObliteration.lean), [SharpObstructions.lean](../IceNineLife/SharpObstructions.lean)）**：
   - 严格建立 $B \implies D$（康托空间 Baire 纲一致死核 `blackHole_has_uniform_dead_core`）、$R \iff \neg D$、$R \implies \neg B$，并在一般各向同性元胞自动机 `toyRule`、空心盾牌与无镜像人字墙中严格证伪反方向 $D \not\Rightarrow B$；
   - 证明有限支撑永不有限步全灭、全平面 `6×6` 必达性、环面有限步全灭、高度/宽度 $\le 3$ 与对角宽 $\le 3$ 无黑洞模式、Kleene 三值 $c/2$ 侵蚀下界及其在周期 7 行波 `waveP7_kleene3_half_c_sharp` 上的绝对锐利性、实心盒 $R+1$ 过挤地平线、`3×3` 全部 512 核 `T=2` 完全可控、以及**通用有限支撑重燃原理**（`finiteSupport_annihilation_reignitable_at`, `finiteSupport_annihilation_not_blackHole`）。
2. **任意半平面 2 步普遍可控性与任意关联抽象域侵蚀障碍（[HalfPlaneControlAndErosion.lean](../IceNineLife/HalfPlaneControlAndErosion.lean)）**：
   - 基于 `strictNat` 强制求值的 256 路并行 SWAR 纯内核引擎，穷举覆核全部 $32,768$ 种未知右半平面边界态，证明左外侧仅存在精确 **3 个** 固定 2 步通用灭杀模式（`halfPlane_2step_universal_kill`）与精确 **17 个** 固定 2 步通用重燃模式（`halfPlane_2step_universal_reignite`），且 $T=1$ 绝对不可重燃（`halfPlane_1step_cannot_reignite_sharp`）；
   - 由此推出：**一切**可靠抽象域（无论保留多少细胞间相关性！）在半平面边界上均必遭受 $v \ge c/2$ 边际侵蚀（`any_sound_abstract_domain_halfPlane_c2_erosion`）；
   - 进一步在四分之一平面角点证明全部 16 种 `2×2` 局部态均可在 1 步由外部实现（`quarterPlane_1step_full2x2_realizable`），迫使一切可靠的 $M_{2\times 2}$ 关联域在角点遭受**光速 $v = c$ 彻底侵蚀至 $\top = \text{0xFFFF}$**（`any_sound_m2x2_quarterPlane_corner_speed_c_erosion`）。
3. **四轴窄带全灭（[Height2Annihilation.lean](../IceNineLife/Height2Annihilation.lean), [Diag2Annihilation.lean](../IceNineLife/Diag2Annihilation.lean), [FiniteSupportCaps.lean](../IceNineLife/FiniteSupportCaps.lean), [Diag3UniversalAnnihilation.lean](../IceNineLife/Diag3UniversalAnnihilation.lean)）**：
   - 高度/宽度 $\le 2$：83 态极小 NFA 2 步全平面清零（时间最优：`height2_T1_impossible`）；高度 $\le 1$ 具真有限支撑 1 步盲端帽；
   - **45° 主/反对角宽 $\le 3$ 通用真有限支撑全灭**：无条件 45° 半平面 $T=1$ 剥离定理（`universal_diagHalfPlane_T1_peel`）一次性排除全部任意长 45° 主/反对角宽 $\le 3$ 构型成为超稳定、永久死核与黑洞模式，并与**正交半平面 $T=1$ 剥离不可能**（`no_orth_halfplane_T1_peeler`）形成严格几何分离。
4. **二维高密度方块阵列与稀疏灰烬云全灭（[Pitch4LatticeAnnihilation.lean](../IceNineLife/Pitch4LatticeAnnihilation.lean), [Pitch3FiniteAnnihilation.lean](../IceNineLife/Pitch3FiniteAnnihilation.lean), [SparseAshAndClusters.lean](../IceNineLife/SparseAshAndClusters.lean), [Pitch3UniversalAnnihilation.lean](../IceNineLife/Pitch3UniversalAnnihilation.lean)）**：
   - 任意 $n\times m$ Pitch-4 方块阵列、任意稀疏方块云、`15×15` 25 方块 Pitch-3 阵列，以及**任意二维 $n\times m$ Pitch-3 方块阵列**（`pitch3_rect_array_finiteSupport_annihilable`）的通用真有限支撑全灭。

---

## 四、Dave Greene 自修复晶体阻碍、高 $T$ 纯内核 LRAT16 证伪与全局静物/周期 2 放电理论（Modules 15, 21–25, 28–29, 31–34）

1. **无周期假设全局 1 步与 2 步 1-比特自修复普遍不可能（[SelfHealingObstructions.lean](../IceNineLife/SelfHealingObstructions.lean), [TwoStepSelfHealing.lean](../IceNineLife/TwoStepSelfHealing.lean)）**：
   - 1 步精确二分；全局 2 步 1-比特双向自修复必迫使演化结果为全死真空（`no_2step_1bit_selfHealing_any_grid`），直接排除一切非空静物与任意周期 $P \ge 1$ 振荡器；附 $T=3$ 49 翻转原点与双格见证。
2. **完全逐点局部、零对称零周期 `T = 2` 零出生不可能性与全周期静态坍缩（[AperiodicT2NoBirth.lean](../IceNineLife/AperiodicT2NoBirth.lean)）**：
   - 将原点 8-Moore 邻域中全部 $C(8,3)=56$ 种 3-活邻域构型经 $D_4$ 归约为 10 个轨道，并由 5 个并行纯内核 LRAT16 证书分片（`AperiodicT2NoBirthCertA..E`）独立 `rfl` 验真，在**无任何对称性、空间周期性、时间周期性或邻格自愈前提**下证明 `no_2step_aperiodic_birth_origin` / `no_2step_aperiodic_birth_cell`；
   - 推出三大逐点局部推论：单格永久熄灭单调性（`pointwise_2step_selfHealing_dead_stays_dead`）、任意周期 $P\ge 1$ 逐点无振荡与静物坍缩（`allPhase_pointwise_2step_selfHealing_periodic_cell_constant`, `allPhase_pointwise_2step_selfHealing_periodic_grid_is_stillLife`）、以及 2 步逐点自愈扩张前沿不可能性（`no_2step_pointwise_expanding_front`）。
3. **严格周期-2 双相非对称、`T = 3` 全平面锐度、`even-D₄` 零出生与高 $T$ 对称周期-2 证伪（[Period2LRATHealing.lean](../IceNineLife/Period2LRATHealing.lean)）**：
   - 纯解析证明偶中心 $D_4$ 中心零出生（`no_evenD4_center_birth`）与偶中心 $D_4$ 周期-2 中心永不振荡（`no_evenD4_p2_center_oscillation`）；
   - 证明零对称严格周期-2 活相单格与双相 2 步自愈不可能（`no_2step_strict_p2_bothPhase_global` + `blinkerEndpointGrid_strict_p2_origin`），并给出 23 细胞 `(1, 0, 1, 1)` 全平面 $\forall e \in \mathbb{Z}^2$ $T = 3$ 绝对锐度见证（`aperiodic_T3_1011_global_sharp`）；
   - 通过纯内核 LRAT16 界盒引擎证伪偶中心 $D_4$ 周期-2 的 $T = 5, R = 2$ 自愈（`no_5step_evenD4_p2_R2_selfHealing` + `evenD4BlockGrid_witness`）及奇中心 $D_4$ 周期-2 的 $T = 6, R = 1$（仅 6 翻转！）自愈（`no_6step_oddD4_p2_R1_selfHealing` + `oddD4TubGrid_witness`）。
4. **有限构型角点、1D 条带与偶对称 $D_4$ $T=3$ 证伪（[FiniteCornerAndStripeHealing.lean](../IceNineLife/FiniteCornerAndStripeHealing.lean)）**：
   - 非空有限静物均不可在 $T \le 5$ 步自修复；非空有限周期 2 振荡器均不可在双相位 $T \le 4$ 步自修复；1D 条带不存在 $T=3$ 自修复；偶对称 $D_4$ 不存在 $T=3, R=2$ 非空自修复。
5. **无周期假设全局静物与周期 2 放电理论（[StillLifeDischarging.lean](../IceNineLife/StillLifeDischarging.lean), [Period2Discharging.lean](../IceNineLife/Period2Discharging.lean), [PolycrystallineDefectEnergy.lean](../IceNineLife/PolycrystallineDefectEnergy.lean)）**：
   - Elkies 静物最大密度 $\rho(S) \le 1/2$、Fubini 灵敏度恒等式、`VVB` 半平面唯一延拓刚性；锐利脆弱度 $\phi_1(S) \ge \rho(S)$、$\phi_2(S) \ge \rho(S)$；周期 2 密度上界 $\rho_{\text{avg}}^{(p_2)} \le 16/31$ 与锐利 1 步脆弱度 $\phi_1^{(p_2)} \ge \rho_{\text{avg}}^{(p_2)}$。

---

## 五、全平面低/高密度簇展开、飞船-灰烬精确分支比、随机汤遍历理论与纯内核 LRAT16 引擎（Modules 17, 23–24, 26, 30–32, 35, 37–39）

1. **全平面 `Glider + Block` 与 `LWSS + Block` 零逃逸飞船完备分类（[GliderBlockZeroOutput.lean](../IceNineLife/GliderBlockZeroOutput.lean), [LwssBlockZeroOutput.lean](../IceNineLife/LwssBlockZeroOutput.lean)）**：
   - 对全平面 $\mathbb{Z}^2$ 任意 $D_4$ 方向、任意平移位置，证明 `Glider + Block` 全部 12 条撞击轨道（`gliderBlock_hit_all12_settle_zero_gliders`, `gliderBlock_universal_dichotomy`，$\mu_{\text{Block}}(G) = 0$）与 `LWSS + Block` 全部 80 种撞击几何（`lwssBlock_hit_all80_settle_zero_ships`, `lwssBlock_universal_dichotomy`，$\mu_{\text{Block}}(\text{LWSS}) = 0$）均在有限步内定型为有界周期-2 灰烬，零逃逸飞船。
2. **全平面 `Glider + Blinker` 精确亚临界 Galton-Watson 分支比主定理（[GliderBlinkerExactRatio.lean](../IceNineLife/GliderBlinkerExactRatio.lean)）**：
   - 建立二分燃料掩码剥离引擎（`swarIterSafeMaskBin_sound`, `encodesBox_peel`）与对角滑移反射对偶（`gliderBlinker_flipDiag_duality`），严密完备分类全部 96 种撞击几何（10 条水平标准轨道输出 0、`d = 3` 经 559 步剥离精确 2 只滑翔机、`d = 1` 经 2,608 步剥离精确 5 只彼此及与核心永久 $L_\infty \ge 3$ 分离的滑翔机），证明精确分支比 **`μ_Blinker(G) = 56/96 = 7/12 < 1`**（`gliderBlinker_exact_ratio_7_12`, `gliderBlinker_universal_dichotomy`）！
3. **低密度 $p \to 0$ 全平面 $|L| \le 4$ 集群精确灰烬分类（[SmallPClusterExpansion.lean](../IceNineLife/SmallPClusterExpansion.lean)）**：
   - 在全平面 $\mathbb{Z}^2$（零包围盒、零连通性、零对称性假设）下，证明 $|L| \le 2$ 在 1 步全灭（`atMost2_dies_step1`）、全部 $|L| \le 4$ 构型至迟在统一时刻 $T = 11$ 锁相为周期 $\le 2$（`every_atMost4_period2_ge11`）且灰烬精确分类为 10 种已知形态（`every_atMost4_exact_ash_classification`）；而 $|L| = 5$ 滑翔机首次实现无界逃逸（`glider5_escapes_sharp`，精确锐利阈值！）。
4. **高密度 $p\to 1$ 空洞聚类刚性与奇对称 $D_4$ 中心永死（[HoleClusterRigidity.lean](../IceNineLife/HoleClusterRigidity.lean)）**：
   - 奇对称 $D_4$ 中心永死；全活背景中全部 $|H| \le 9$ 空洞聚类终生有界且最终周期 $\le 2$，而 $|H| = 10$ 首次生成无界逃逸滑翔机（`holes10_glider_unbounded`）。
5. **随机汤遍历理论与去相关反黑洞判据（[RandomSoupErgodic.lean](../IceNineLife/RandomSoupErgodic.lean)）**：
   - Borel 可测性基石、真空 0-1 律、单晶及零密度晶界多晶周期晶体零概率、遍历对偶三角，以及 Ring-20 / Halo-12 局部活度与去相关反黑洞判据。
6. **纯内核 SWAR 位板与零-Tseitin 16 叉树 LRAT16 引擎（[SwarBitboard.lean](../IceNineLife/SwarBitboard.lean), [SwarTriBitboard.lean](../IceNineLife/SwarTriBitboard.lean), [PureKernelLRAT.lean](../IceNineLife/PureKernelLRAT.lean), [PureKernelLRAT16.lean](../IceNineLife/PureKernelLRAT16.lean), [PureKernelLRAT16Bounded.lean](../IceNineLife/PureKernelLRAT16Bounded.lean)）**：
   - 通用零-Tseitin 纯内核 LRAT/RUP 引擎升级为严格自底向上 16 叉树 `T16_4` + 无装箱 50-bit `U16S2` 分块流 + 界盒验证接口 `verifyZeroTseitinLRAT16_sound_box`，直接支撑全部非周期与高 $T$ 对称 LRAT16 证书在纯内核 `rfl` 下高效验证。

---

## 六、尚未解决的五大开放目标与精准数学障碍

1. **一般任意尺寸黑洞模式（$B$）与超稳定构型（$S$）存在性**：已全面攻克四轴宽 $\le 2$、45° 宽 $\le 3$、任意 $n\times m$ Pitch-3/Pitch-4 方块阵与任意稀疏方块云，并在独立验证中攻克 `VVB(M,80)`、`VVB(26,N)`、`15×15` 高密度阵列及 `H64v6` 的 4 条完整 `2^{36}` 接缝，但一般任意尺寸 `N×N` 的无条件通用有限支撑全灭或反例仍待最终闭合。
2. **随机汤真空 0-1 律的具体取值**：Lean 4 已完成全平面 $p \to 0$（$|L| \le 4$ vs $|L| = 5$）、$p \to 1$（$|H| \le 9$ vs $|H| = 10$）首阶锐利阈值分类，以及核心首阶灰烬全平面精确分支比 $\mu_{\text{Block}}(G) = 0$、$\mu_{\text{Block}}(\text{LWSS}) = 0$、$\mu_{\text{Blinker}}(G) = 7/12 < 1$（组合首阶 $7/36 < 1$）；独立精确计算完成 9-灰烬多飞船代数、`1024×1024` 可和衰减与 Gosper/Switch Engine 淬灭，但严格排除任意大尺度未知自持扩张器在稀疏灰烬中实现 $R_0 > 1$ 的全局概率引理仍未建立。
3. **正密度 Voronoi 多晶泡沫与 $T_{\text{heal}} \ge 3$ 步自修复晶体**：已完成 $T \in \{1,2\}$ 全局及逐点无周期自修复证伪（Lean 4）、$T \in \{1,2,3,4\}$ 静物锐利脆弱度 $\phi_T(S) \ge \rho(S)$（$T=1,2$ Lean 4；$T=3,4$ 与锐利 $\phi_2^{(p_2)} \ge \rho_{\text{avg}}$ 独立零信任验毕）、零对称全局 `p1 T = 4`（16/16 LRAT）与 `p3 T = 3`（46/46 UNSAT）独立证伪，但一般无周期 $T \ge 3$ 双向全局自修复及正密度 Voronoi 多晶泡沫仍待突破。

---

## 七、公理与可信计算基审计

运行 [VerifyAxioms.lean](../VerifyAxioms.lean) 可由 Lean 4 内核逐一核验全部 **315 条核心定理** 的底层公理依赖：

```bash
lake env lean VerifyAxioms.lean
```

全部 315 条定理仅依赖 Lean 4 内核的三条标准公理（或其子集）：`propext`、`Classical.choice`、`Quot.sound`；零 `sorryAx`、零自定义公理、零反射求值公理（`Lean.ofReduceBool`）、零源码禁用关键字。
