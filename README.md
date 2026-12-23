# IceNine：康威生命游戏（B3/S23）中 IceNine、多晶晶界缺陷、黑洞模式阻碍与随机汤遍历理论的 Lean 4 形式化研究

本项目使用 **Lean 4**（`v4.37.1`，纯核心库、零外部依赖）对标准康威生命游戏（Conway's Game of Life，规则 `B3/S23`，定义在无限二维格点 $\mathbb{Z}^2$ 上）中的 **IceNine 存在性问题**、**Dave Greene 式多晶晶界/位错/缺陷变体**、**对抗性黑洞模式（Black Hole Pattern）结构性阻碍** 与 **随机汤（Random-Soup）遍历理论** 开展了系统性的原创数学研究与严格形式化证明。

- **零 `sorry`**：全部 10 个 Lean 4 模块、41 条核心定理均由 Lean 4 内核完整检查通过；
- **零自定义公理 / 零 `native_decide`**：所有主定理仅依赖 Lean 4 的标准基础公理（`[propext, Classical.choice, Quot.sound]` 的子集）；
- **零 Mathlib 依赖**：纯 Lean 4 核心库构建，全量洁净编译与内核公理审计仅需约半分钟；
- **严格区分已证定理与尚未解决的开放边界**：文档诚实记录所有已证定理、计算实验结果、受阻路线与距离完全解决开放问题所欠缺的关键引理。

---

## 一、研究结论全景（严格区分“已证”与“未解”）

在康威生命游戏（`B3/S23`）中，“IceNine”问题按数学量化方式可分为多个层次。本项目在以下方向取得了严格 Lean 4 形式化定理，同时也清晰标明了尚未解决的核心开放边界：

### （A）已严格形式化证明的定理（Lean 4，零 `sorry`）

1. **对抗性单晶 IceNine 不存在性（`IceNineLife/IceNine.lean`）**
   - 即使允许随外部背景 $c$ 任意变化的空间平移 $v \in \mathbb{Z}^2$、$D_4$ 旋转/镜像与双向整数时间偏移 $\phi_2 - \phi_1 \in \mathbb{Z}$，**任何非消亡目标轨迹 $A$**（静物、周期琼脂、准晶体或任意至少有一格无限次存活的轨迹）都不存在对抗性 IceNine；任何对抗性 IceNine 必然退化为对抗性黑洞模式。
2. **允许永久缺陷、晶界与错位的多晶对抗性 IceNine（`IceNineLife/Density.lean`, `DefectIceNine.lean`, `Polycrystalline.lean`）**
   - **有限缺陷**：仍无法产生任何无限非消亡晶体/准晶体；
   - **渐近零密度无限缺陷（如任意有限条 1D 裂纹/位错线）**：目标轨迹的非消亡细胞集渐近密度必为 $0$，无法产生任何正下密度晶体/准晶体；
   - **多晶零密度晶界（允许无穷多个不同取向/平移/相位的晶畴 + 零密度永久晶界与缺陷）**：**不存在**于任何严格非周期准晶体（Sturmian/Fibonacci/Penrose/Cut-and-Project）或任何非空空间周期晶体/琼脂；
   - **正密度 Voronoi 多晶泡沫定量限制**：在周期平铺 `tiledGrid R M` 上，即使允许正密度晶界网，任何无缺陷单晶块的半径严格小于 $M + L$（$L$ 为准晶体在移位 $(M,0)$ 下的失配半径）；且正密度多晶泡沫仍与对抗性黑洞模式严格互斥。
3. **对抗性黑洞模式的结构性阻碍与精确宽度下界（`IceNineLife/BlackHoleSuperstable.lean`, `BlackHoleObstructions.lean`）**
   - 与广义、定点保护型、有限窗口型超稳定构型及正密度多晶泡沫全部**严格互斥**；
   - **有限支撑永不灭绝二分**：黑洞模式的**任何有限支撑扩张都不可能在有限步内全灭**，形成与**环面有限步全灭定理**（在所有 $M \times M$ 环面平铺上必须在有限步内全灭）的尖锐动力学对比；
   - **全平面 `6×6` 必达性**：任何匹配黑洞种子的格局，其演化史活细胞必击中种子外的**每一个 `6×6` 方框**；
   - **四族任意长窄带无黑洞模式定理（精确无穷族证伪）**：
     - 借助 **15 态周期 3 + Neumann 镜面 `2×2` 方块防火墙**，证明不存在任何**高度 $\le 3$**（$N \times 3$）或**宽度 $\le 3$**（$3 \times N$）的黑洞模式（长度 $N$ 任意大！）；
     - 借助 **1 态静态 Tub 45° 对角大坝**，证明不存在任何 **45° 主对角带宽 $\le 3$**（$d_0 \le x - y \le d_0 + 2$）或**反对角带宽 $\le 3$**（$u_0 \le x + y \le u_0 + 2$）的黑洞模式（沿对角长度任意大！）；
   - **康托空间 Baire 纲一致永久死核归约**：若存在任意黑洞模式，则对任意 $K$ 必存在有限扩张与统一时刻 $T$，强制 $[-K, K]^2$ 对一切外部背景在 $t \ge T$ 永久为死；
   - **三值 Kleene 逻辑 $c/2$ 必然侵蚀定理**：局部三值逻辑 `{dead, alive, unknown}` 无法保持任意死核，不确定性至少以 $c/2$ 速度向内推进。
4. **随机汤（Random-Soup）遍历理论（`IceNineLife/RandomSoupErgodic.lean`）**
   - 在康托空间 $\{0,1\}^{\mathbb{Z}^2}$ 上显式构造 Borel $\sigma$-代数并证明演化单点、全平面消亡、有限盒计数及零密度收敛事件全部 Borel 可测；
   - **真空随机汤 0-1 律**：在任意全支撑、$\mathbb{Z}^2$-平移不变且遍历的随机汤测度（如所有 $0 < p < 1$ 的 i.i.d. $\text{Bernoulli}(p)$ 汤）下，有限种子以正概率（或条件概率 $1$）清零随机汤，**当且仅当未加种子的纯随机汤本身以概率 $1$ 处处消亡**；
   - **周期晶体/琼脂随机汤零概率定理（含零密度缺陷与多晶零密度晶界）**：对任意非空空间-时间周期晶体/琼脂 $A$，即使允许随机依赖初态的 $D_4$ 旋转、平移、时间相位、零密度永久缺陷，乃至**无穷多错位晶畴与零密度永久晶界**，收敛到 $A$ 的事件（及其 Borel 外包）测度严格为 **$0$**——不存在任何有限种子能以任何正概率触发。

### （B）尚未解决的核心开放问题与诚实边界

以下两类核心问题**尚未在本项目中获得最终解决**（亦仍为 `B3/S23` 元胞自动机理论的未解公开难题）：

1. **一般大尺寸（高度 $\ge 4$、宽度 $\ge 4$ 且对角宽 $\ge 4$）对抗性黑洞模式与超稳定构型的存在性**
   - 注：我们已通过 C++ 有限支撑外部清零搜索，计算验证了**全部 $2^{16} = 65,536$ 个 $4\times 4$ 构型**均存在有限支撑外部格局将其在有限步内清零，结合已形式化定理 `blackHole_finiteSupport_never_dies` 排除了全部 $4\times 4$ 黑洞与超稳定构型（该大规模穷举搜索为计算实验结果，尚未压缩导入 Lean 内核）。
   - 对一般任意尺寸，由 Baire 纲归约定理 `blackHole_has_uniform_dead_core`，否定黑洞模式等价于证明：**对任意有限构型 $P_1$ 与任意 $T_1 \in \mathbb{N}$，存在匹配 $P_1$ 的外部背景 $c$ 与 $t \ge T_1$ 使 $\text{evolve}(c, t)(0, 0) = \text{true}$**；而我们已验证所有 $W \times H \le 24$ 的正交/扭曲柱面及 $D_4/C_4$ 对称反应式防火墙（除 $P=3$ 与 45° $H=3$ 外）最大不动点均为空，意味着任何更高宽度的“防火墙型”证明必须突破静态/小周期障碍。
2. **随机汤的真空 0-1 归属与正密度 Voronoi 多晶泡沫 IceNine**
   - 虽然 `randomSoup_vacuum_zero_one_law` 证明了有限种子无法改变随机汤清零概率的 0-1 属性，但确定标准 `B3/S23` 中 i.i.d. $\text{Bernoulli}(p)$ 随机汤的纯自发灭绝概率究竟是 $0$ 还是 $1$，仍是高度非平凡的动力学公开问题（预期在 `B3/S23` 中为 $0$，因为存在稀疏自发孤立静物，但需严格控制外部灰烬无法 100% 破坏它们）。
   - 若放宽为允许**正密度 Voronoi 晶界网**（例如晶粒半径 $O(M)$、晶界密度 $\Theta(1/M)$ 的多晶泡沫），该过程在遍历论上是 Bernoulli 位移的混合因子，我们的零密度遍历阻碍与周期平铺阻碍均不再适用；在 `B3/S23` 中此类正密度多晶泡沫 IceNine 是否存在仍属开放问题。

更详尽的数学推导、计算实验数据、受阻路线分析与缺失引理清单请参阅：[docs/PROOF_OVERVIEW.md](docs/PROOF_OVERVIEW.md)。

---

## 二、核心形式化定理清单（41 条）

| 模块文件 | 核心定理 | 数学含义 |
| --- | --- | --- |
| `GameOfLife.lean` | `evolve_translate`, `step_uniform_neighborhood` | 平移等变性；全一致 $3\times 3$ 邻域下一步必死 |
| `Symmetry.lean` | `D4.step_d4_equivariant` | 8 元二面体群 $D_4$ 下 `B3/S23` 严格等变 |
| `IceNine.lean` | `adversarial_iceNine_eventually_dead` 及 5 条推论 | 任意对抗性单晶 IceNine 目标必逐点归零；非消亡/静物/周期琼脂均不存在 |
| `BlackHoleSuperstable.lean` | `isBlackHolePattern_iff_vacuum_iceNine`, `adversarial_iceNine_is_blackHole`, 4 条互斥定理 | 黑洞模式 $\iff$ 真空 IceNine；黑洞与三类超稳定构型严格互斥 |
| `Density.lean` | `zeroDensity_has_clean_box` | 零密度集合平移/$D_4$/仿射不变；必含任意大洁净方框 |
| `DefectIceNine.lean` | `finiteDefect_iceNine_eventually_dead_outside_box`, `no_infinitelyNonVanishing_finiteDefect_iceNine`, `zeroDensityDefect_iceNine_forces_zeroDensity_target`, `no_positiveDensity_zeroDensityDefect_iceNine` | 有限缺陷无法生成无限晶体/准晶体；零密度缺陷迫使目标零密度 |
| `Polycrystalline.lean` | `clean_box_single_grain`, `quasicrystal_tiling_grain_radius_bound_x/y`, `no_quasicrystal_polycrystalline_iceNine`, `no_nonempty_spatialPeriodic_polycrystalline_iceNine`, `blackHole_and_positiveDensityCrystal_mutually_exclusive` | 准晶体平铺晶粒半径定量上界 $< M+L$；准晶体与周期晶体均无零密度晶界多晶 IceNine；正密度多晶泡沫与黑洞互斥 |
| `BlackHoleObstructions.lean` | `blackHole_finiteSupport_never_dies`, `blackHole_visits_every_6x6`, `mirrorGutter_forever_dead`, `blackHole_torus_dies_in_finite_time`, `no_height3/width3/diagMinus3/diagPlus3_blackHole_pattern`, `blackHole_has_uniform_dead_core`, `kleene3_erosion_half_c` | 有限支撑永不灭绝、全平面 `6×6` 必达、环面有限步全灭、四族宽 $\le 3$ 无限长窄带无黑洞、Baire 纲一致死核归约、Kleene 三值 $c/2$ 侵蚀 |
| `RandomSoupErgodic.lean` | `randomSoup_vacuum_zero_one_law`, `no_randomSoup_periodic_iceNine`, `no_randomSoup_periodic_stillLife_iceNine`, `polycrystalline_implies_hull`, `no_randomSoup_polycrystalline_periodic_iceNine` | 随机汤真空 0-1 律；非空空间-时间周期晶体/琼脂在零密度缺陷及多晶零密度晶界下概率严格为 0 |

---

## 三、目录结构

```text
IceNine/
├── LICENSE                                  # MIT 开源许可证
├── README.md                                # 中文项目总览（本文件）
├── lean-toolchain                           # 锁定 Lean 4 工具链版本 (v4.37.1)
├── lakefile.toml                            # Lake 构建配置
├── IceNineLife.lean                         # 库根模块入口（导入全部 10 模块）
├── VerifyAxioms.lean                        # 全部 41 条核心定理的 #print axioms 审计脚本
├── docs/
│   └── PROOF_OVERVIEW.md                    # 中文详细数学导览、计算实验与开放边界报告
├── IceNineLife/
│   ├── GameOfLife.lean                      # 标准 B3/S23 生命游戏模型与基本引理
│   ├── Symmetry.lean                        # 8 元二面体群 D₄ 及其 B3/S23 等变性
│   ├── Tiling.lean                          # 有限种子、IceNine 定义与 M×M 周期平铺
│   ├── IceNine.lean                         # 对抗性单晶 IceNine 不存在主定理与推论
│   ├── BlackHoleSuperstable.lean            # 黑洞模式与超稳定构型互斥定理
│   ├── Density.lean                         # ℤ² 有限盒计数、渐近零密度与正下密度理论
│   ├── DefectIceNine.lean                   # 有限缺陷与零密度稀疏缺陷 IceNine 不存在性
│   ├── Polycrystalline.lean                 # 多晶晶界、准晶体晶粒半径上界与正密度互斥性
│   ├── BlackHoleObstructions.lean           # 黑洞模式 7 大结构阻碍定理（含 4 族宽≤3 防火墙与 Baire 纲）
│   └── RandomSoupErgodic.lean               # 康托空间 Borel 可测性、真空 0-1 律与多晶周期晶体零概率定理
└── .github/workflows/
    └── lean_action_ci.yml                   # GitHub Actions 自动编译与公理审计工作流
```

---

## 四、本地复现与公理审计

### 1. 环境准备

安装 [elan](https://github.com/leanprover/elan)（Lake 会根据 [lean-toolchain](lean-toolchain) 自动拉取 `leanprover/lean4:v4.37.1`）：

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
```

### 2. 全量洁净编译

```bash
git clone https://github.com/JDK8u341/IceNine.git
cd IceNine
lake clean && lake build
```

### 3. 公理审计与源码扫描

```bash
lake env lean VerifyAxioms.lean
```

预期全部 41 条定理仅输出 Lean 4 标准公理（`[propext, Classical.choice, Quot.sound]` 及其子集），不包含 `sorryAx`、`Lean.ofReduceBool` 或任何自定义公理。

```bash
grep -En '\b(sorry|axiom|admit|native_decide|unsafe|implemented_by|extern)\b' IceNineLife.lean IceNineLife/*.lean
```

预期零匹配输出。

---

## 五、开源协议

本项目采用 [MIT License](LICENSE) 开源许可协议。