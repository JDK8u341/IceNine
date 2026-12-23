# IceNine：康威生命游戏（B3/S23）中 IceNine、多晶晶界缺陷、黑洞/超稳定阻碍、自修复分类与随机汤遍历理论的 Lean 4 形式化研究

本项目使用 **Lean 4**（`v4.37.1`，纯核心库、零外部依赖）对标准康威生命游戏（Conway's Game of Life，规则 `B3/S23`，定义在无限二维格点 $\mathbb{Z}^2$ 上）中的五大核心难题——**IceNine 存在性**、**Dave Greene 式多晶晶界与自修复晶体**、**对抗性黑洞模式（Black Hole Pattern）**、**超稳定构型（Superstable Pattern）** 与 **随机汤（Random-Soup）遍历理论**——开展持续原创数学研究与严格形式化证明。

- **零 `sorry`**：全部 **17 个 Lean 4 模块、115 条核心定理** 均由 Lean 4 内核完整验证通过；
- **零自定义公理 / 零 `native_decide`**：所有主定理仅依赖 Lean 4 的标准基础公理（`[propext, Classical.choice, Quot.sound]` 的子集）；
- **零 Mathlib 依赖**：纯 Lean 4 核心库构建，全量洁净编译与内核公理审计高效可复现；
- **严格区分证据层级**：文档明确区分【Lean 4 形式化定理】、【独立穷举计算验证】、【SAT/模拟探索】与【尚未解决的开放问题】，绝不将充分/必要条件混同为等价结论。

---

## 一、研究结论全景（严格区分“已证”与“未解”）

### （A）已严格形式化证明的定理（Lean 4，17 模块 / 115 条核心定理，零 `sorry`）

1. **对抗性单晶 IceNine 不存在性（`IceNineLife/IceNine.lean`）**
   - 即使允许随外部背景 $c$ 任意变化的空间平移 $v \in \mathbb{Z}^2$、$D_4$ 旋转/镜像与双向整数时间偏移 $\phi_2 - \phi_1 \in \mathbb{Z}$，**任何非消亡目标轨迹 $A$** 均不存在对抗性 IceNine；任何对抗性 IceNine 必退化为对抗性黑洞模式。
2. **允许永久缺陷、晶界与错位的多晶对抗性 IceNine（`Density.lean`, `DefectIceNine.lean`, `Polycrystalline.lean`）**
   - 有限缺陷无法产生无限非消亡晶体/准晶体；渐近零密度缺陷迫使目标非消亡集渐近密度为 $0$；
   - 允许无穷多晶畴 + 零密度永久晶界时，任何严格非周期准晶体与非空空间周期晶体/琼脂均不存在多晶 IceNine；
   - **正密度 Voronoi 多晶泡沫定量限制**：在周期平铺 `tiledGrid R M` 上，任意无缺陷单晶块半径严格小于 $M + L$，且缺陷+晶界具有紧致**线性下界 $\Omega(1/(M\cdot L))$**（`quasicrystal_tiling_linear_defect_density_lower_bound`）；正密度多晶泡沫仍与黑洞模式严格互斥。
3. **黑洞（$B$）/ 永久死核（$D$）/ 可重燃（$R$）/ 超稳定（$S$）精确逻辑结构与四族宽 $\le 3$、宽 $\le 2$、二维 Pitch-4 无穷族排除**
   - **精确逻辑分离（`BlackHoleSuperstable.lean`, `DeadCoreAndObliteration.lean`）**：$B \implies D$（Baire 纲）、$R \iff \neg D$、故 $R \implies \neg B$ 为**单向充分条件**；通过一般各向同性元胞自动机 `toyRule`、空心盾牌及 `P=3` 无右侧镜像人字墙（`wallP3_chevron_emptyRight_inv`）严格证明反方向 $D \not\Rightarrow B$；
   - **四族任意长宽 $\le 3$ 无黑洞模式（`BlackHoleObstructions.lean`）**：高度 $\le 3$、宽度 $\le 3$（15 态周期 3 防火墙）、45° 主/反对角宽 $\le 3$（静态 Tub 对角大坝）均不存在黑洞模式；
   - **四族任意长宽 $\le 2$ 全平面湮灭——同时排除全部宽 $\le 2$ 超稳定构型、永久死核与黑洞（`Height2Annihilation.lean`, `Diag2Annihilation.lean`, `FiniteSupportCaps.lean`）**：
     - 高度/宽度 $\le 2$（$N\times 2$ / $2\times N$）：基于 83 态极小 NFA 子集不变式，**全部在 2 步内全平面清零**（`exists_height2_twoStep_annihilator`），且严格证明 **1 步清零不可能**（`height2_T1_impossible`，时间最优！）；
     - 45° 主/反对角宽 $\le 2$：显式周期 2 **1 步盲三明治** `diag2Sandwich` 一步全灭；
     - 高度 $\le 1$ 进一步具有**真有限支撑 1 步盲端帽**（`step_finiteSandwich110_all_false`，高度 7、宽 $N+6$）；
   - **首个任意大二维无穷族的真有限支撑湮灭（`Pitch4LatticeAnnihilation.lean`）**：对**任意** $n, m \in \mathbb{N}$，任意 $n\times m$ Pitch-4 `2×2` 方块阵列均可通过稀疏滑翔机齐射逐块 8 步湮灭为全零真空，结合**通用有限支撑重燃原理**（`finiteSupport_annihilation_reignitable_at`, `finiteSupport_annihilation_not_blackHole`），严格证明其全点任意晚可重燃，绝非超稳定构型、永久死核或黑洞模式；同时证明 Pitch-3 单块角删必然在 `(2,2)` 引发诞生失稳（`pitch3_corner_deletion_instability`）。
4. **锐利动力学障碍与局部完全可控性（`SharpObstructions.lean`）**
   - **Kleene 三值 $c/2$ 速度绝对锐利性（`waveP7_kleene3_half_c_sharp`）**：周期 7 垂直行波 `##...#.` 在精确 `B3/S23` 中实现严格 $c/2$ 扰动边界，证明任何可靠抽象域在半平面上均不可能超越 $c/2$；
   - **实心方盒超光锥 1 步地平线（`solidBox_dead_horizon_R_plus_1`）**：实心 $(2R+1)\times(2R+1)$ 全活盒迫使中心在 $1 \le t \le R+1$ 连续死亡；
   - **`3×3` 全部 512 核 `T=2` 完全可控**：单 16 细胞实心环同步清零全部 512 核，10 个显式外部构型同步重燃全部 512 核。
5. **Dave Greene 自修复晶体：无周期假设 1 步 1-比特精确二分分类（`SelfHealingObstructions.lean`）**
   - **双向 1 步 1-比特自修复普遍不可能（`no_1step_1bit_selfHealing_any_grid`）**：对**任意**格局（不作任何空间/时间周期性或有限支撑假设！），若单点翻转 1 步均自修复，则演化结果必为全死真空（立即排除一切非空静物与任意周期 $P\ge 1$ 振荡器）；
   - **单向自修复精确二分**：增点自修复静物（`0→1`）必满足每活细胞活邻数为 `2`（正例：斑马条纹琼脂 `zebraGrid_1step_addOnly_selfHealing`）；删点自修复静物（`1→0`）必满足每活细胞活邻数为 `3`（正例：`2×2` 方块 `unitBlockGrid_1step_deleteOnly_selfHealing`），二者在活细胞度数上严格互斥！
6. **随机汤（Random-Soup）遍历理论与遍历对偶三角（`RandomSoupErgodic.lean`）**
   - 真空随机汤 0-1 律、单晶及零密度晶界多晶周期晶体/琼脂零概率定理；
   - **遍历对偶三角**：黑洞存在 $\implies$ 随机汤必以概率 1 灭绝（`blackHole_implies_randomSoup_full_extinction`）；超稳定存在 $\implies$ 随机汤必以概率 0 灭绝（`superstable_implies_randomSoup_zero_extinction`），反之亦然！

### （B）独立计算实验验证进展（非 Lean 内核依赖）

- 全部 $2^{16} = 65,536$ 个 `4×4` 构型 100% 存在有限支撑清零器；
- 全部 $2^{25} = 33,554,432$ 个 `5×5` 核在 `T=4` 无强制 0（56 外部认证）亦无强制 1（4 外部认证），精确最大死亡窗口 `{1,2,3}`；全部 $2^{21}$ 个无限长 `Height-3` 因果锥在 `T=3` 无强制 0；全部 $2^{25}$ 个无限长 `Diag-Width-3` 因果锥在 `T ∈ {3,4}` 无强制 0；
- **攻克 `15×15`（$[-7,7]^2$）25 方块 Pitch-3 阵列及全部 $n=1..7$（至 `20×20` 49 方块）Pitch-3 阵列**：仅用 **1–2 架滑翔机（5–10 活细胞）**即触发干净链式反应全灭（`15×15` 精确在 `t = 88` 步归零）；Beehive / Tub / Loaf 晶格均具通用单滑翔机逐块剥离器；
- `Height-3`（185/185 条）与 `Diag-Width-3, 4, 5`（各 20/20 条）SAT 实验均在 `T=2` 全灭。

### （C）尚未解决的五大原始开放目标

1. 一般任意尺寸（高 $\ge 4$、宽 $\ge 4$、对角宽 $\ge 4$）有限**黑洞模式（$B$）**存在性；
2. 一般任意尺寸有限**超稳定构型（$S$）**存在性；
3. i.i.d. $\text{Bernoulli}(p)$ 随机汤自发灭绝概率究竟为 **0** 还是 **1**；
4. 允许**正密度 Voronoi 晶界网**的多晶泡沫 IceNine 存在性；
5. $T_{\text{heal}} \ge 2$ 步自修复、持续扩张的 Dave Greene 原始 IceNine 存在性。

详尽数学导览请参阅 [docs/PROOF_OVERVIEW.md](docs/PROOF_OVERVIEW.md)，持续研究日志与受阻路线审计请参阅 [docs/RESEARCH_LOG.md](docs/RESEARCH_LOG.md)。

---

## 二、目录结构（17 个 Lean 4 模块 / 115 条核心定理）

```text
IceNine/
├── LICENSE                                  # MIT 开源许可证
├── README.md                                # 中文项目总览（本文件）
├── lean-toolchain                           # 锁定 Lean 4 工具链版本 (v4.37.1)
├── lakefile.toml                            # Lake 构建配置
├── IceNineLife.lean                         # 库根模块入口（导入全部 17 模块）
├── VerifyAxioms.lean                        # 全部 115 条核心定理的 #print axioms 审计脚本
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
│   ├── SharpObstructions.lean               # P=7 c/2 锐利行波、全活方盒地平线、3×3 可控、P=3 无镜像墙、重燃原理
│   ├── FiniteSupportCaps.lean               # H=2 单步下界、Pitch-3 角删失稳、H=1 真有限支撑端帽
│   ├── SelfHealingObstructions.lean         # 无周期假设 1 步 1-比特自修复二分分类（斑马 vs 方块 vs 双向不可能）
│   ├── Pitch4LatticeAnnihilation.lean       # 任意二维 n×m Pitch-4 方块阵列有限支撑滑翔机湮灭
│   └── RandomSoupErgodic.lean               # Borel 可测性、真空 0-1 律、多晶零概率与遍历对偶三角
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

预期全部 **115 条核心定理** 仅依赖 Lean 4 标准公理（`[propext, Classical.choice, Quot.sound]` 及其子集），且禁用关键字扫描为零匹配。

---

## 四、开源协议

本项目采用 [MIT License](LICENSE) 开源许可协议。