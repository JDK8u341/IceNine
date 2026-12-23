# 详细研究导览、形式化证明与开放边界报告

本文档为 [IceNine](../README.md) 仓库中全部 10 个 Lean 4 形式化模块与配套原创计算研究的中文数学总览，完整呈现：
1. 全部已严格形式化证明的 6 大类定理及证明逻辑；
2. 原创计算实验（SAT/CEGAR、反应式防火墙搜索、`4×4` 全空间有限支撑清零）的结果与机制分析；
3. 面对核心开放问题时各条攻击路线的具体数学障碍，以及距离完全解决所欠缺的精确引理。

---

## 一、标准康威生命游戏（B3/S23）基础模型

见 [IceNineLife/GameOfLife.lean](../IceNineLife/GameOfLife.lean)、[IceNineLife/Symmetry.lean](../IceNineLife/Symmetry.lean) 与 [IceNineLife/Tiling.lean](../IceNineLife/Tiling.lean)：

- 格点 `Coord := Int × Int`，格局 `Grid := Coord → Bool`，轨迹 `Trajectory := Nat → Grid`；
- 显式累加 8 个 Moore 邻居得到 `liveNeighbors`，按标准 `B3/S23` 定义 `lifeRule`、`step` 与 `evolve`；
- 已证基础性质：
  - `evolve_translate`：演化与二维平移严格交换；
  - `D4.step_d4_equivariant` / `evolve_d4_equivariant`：演化在 8 元二面体群 $D_4$ 下严格等变；
  - `step_uniform_neighborhood`：若 $p$ 的 $3\times 3$ 闭邻域全为 `false`（0 活邻）或全为 `true`（8 活邻），则下一步 `step g p = false`。

---

## 二、对抗性单晶与带缺陷/多晶晶界 IceNine（Modules 4, 6, 7, 8）

### 2.1 对抗性单晶 IceNine 不存在性（[IceNineLife/IceNine.lean](../IceNineLife/IceNine.lean)）

对任意有限种子 `seed`（包含于 $[-R, R]^2$），分别用互质周期 $M_1 = 2R+1$ 与 $M_2 = 2R+2$ 构造周期平铺格局 `tiledGrid seed.state R M`。由平移不变性与 $D_4$ 轴向映射闭性，目标轨迹 $A$ 在大时刻同时具有周期 $M_1$ 与 $M_2$，从而具有单位步平移不变性 $(1,0)$ 与 $(0,1)$；结合 `step_uniform_neighborhood` 迫使 $A$ 在每个坐标最终永久归零（`adversarial_iceNine_eventually_dead`）。

### 2.2 有限缺陷与渐近零密度稀疏缺陷（[IceNineLife/Density.lean](../IceNineLife/Density.lean), [IceNineLife/DefectIceNine.lean](../IceNineLife/DefectIceNine.lean)）

在纯 Lean 4 核心库上建立有限盒计数 `countInBox`、渐近零密度 `HasZeroDensity` 与正下密度 `HasPositiveLowerDensity` 理论，证明平移/$D_4$/仿射不变性与抽屉洁净盒引理 `zeroDensity_has_clean_box`（零密度坏点集外必存在任意大半径 $K$ 的洁净正方形）。由此证明：
- `finiteDefect_iceNine_eventually_dead_outside_box` / `no_infinitelyNonVanishing_finiteDefect_iceNine`：允许任意依赖背景的有限永久缺陷区域时，目标轨迹在某个有限盒之外必处处消亡；
- `zeroDensityDefect_iceNine_forces_zeroDensity_target` / `no_positiveDensity_zeroDensityDefect_iceNine`：允许渐近密度为 $0$ 的任意无穷缺陷集（例如任意有限条 1D 裂纹、位错线或稀疏点缺陷）时，目标轨迹的非消亡细胞集渐近密度仍必为 $0$，从而排除任何正下密度晶体/准晶体。

### 2.3 Dave Greene 多晶晶界、错位与准晶体定量上界（[IceNineLife/Polycrystalline.lean](../IceNineLife/Polycrystalline.lean)）

为忠实形式化 Dave Greene 原文“不同种子相遇后形成永久晶界、错位和微小缺陷的准晶体”的设想，我们引入允许**任意无穷多晶畴**的分解 `PolycrystallineDecomposition ι` 及正交晶界 `IsGrainBoundary`：
1. **连通性引理 `clean_box_single_grain`**：任意不含晶界点的正方形区域必属于单一晶畴；
2. **定量晶粒半径上界（`quasicrystal_tiling_grain_radius_bound_x/y`）**：**即使允许正密度 Voronoi 多晶晶界网**，在周期平铺 `tiledGrid R M` 的演化中，只要准晶体在移位 $(M, 0)$（或 $(0, M)$）下具有一致失配半径 $L$（`UniformlyDisagreed`），就不存在任何半径达到 $M + L$ 的无缺陷单晶块；
3. **零密度晶界多晶不存在定理**：
   - `no_quasicrystal_polycrystalline_iceNine`：任何严格非周期准晶体（`IsStrictlyAperiodicQuasicrystal`，涵盖 Sturmian/Fibonacci/Penrose/Cut-and-Project）均不存在零密度晶界多晶 IceNine；
   - `no_nonempty_spatialPeriodic_polycrystalline_iceNine`：任何非空空间周期晶体/琼脂均不存在零密度晶界多晶 IceNine；
4. **正密度泡沫与黑洞互斥（`blackHole_and_positiveDensityCrystal_mutually_exclusive`）**：即使进一步放宽到允许正密度晶界的 Voronoi 多晶泡沫（只需保留正下密度非消亡晶格细胞），仍与对抗性黑洞模式严格互斥。

---

## 三、对抗性黑洞模式结构阻碍与四族无穷窄带证伪（[IceNineLife/BlackHoleObstructions.lean](../IceNineLife/BlackHoleObstructions.lean)）

黑洞模式与各类超稳定构型的互斥性见 [IceNineLife/BlackHoleSuperstable.lean](../IceNineLife/BlackHoleSuperstable.lean)。在此基础上，我们在 [IceNineLife/BlackHoleObstructions.lean](../IceNineLife/BlackHoleObstructions.lean) 中证明了 7 组全新的原创结构定理：

1. **有限支撑永不灭绝二分定理（`blackHole_finiteSupport_never_dies`）**：
   若 `seed` 为黑洞模式，则**不存在任何**匹配 `seed` 的有限支撑格局 $c$ 能在有限步 $T$ 内彻底清零。证明：若在 $T$ 步全灭，由光速 $c=1$ 其全部演化史落在有限盒 $[-(M+T), M+T]^2$ 内；在其外远端放置一个孤立 $2\times 2$ 方块静物，二者终生互不干扰（`evolve_overlay_block_disjoint`），方块永不灭绝，矛盾！
2. **全平面 `6×6` 必达性定理（`blackHole_visits_every_6x6`）**：
   更强地，任何匹配黑洞种子的无限格局 $c$，其全部演化史活细胞必须击中种子外**每一个 `6×6` 保护方框** `q + [-2, 3]²`（精确保护半径：方块 `q + [0,1]²` 距外围活细胞需保持 $L^\infty$ 距离 $\ge 2$，以杜绝边缘 2+1 诞生干扰）。
3. **偶数镜像沟槽与环面有限步全灭定理（`mirrorGutter_forever_dead`, `blackHole_torus_dies_in_finite_time`）**：
   - 任何关于垂直轴 $x = a$ 偶对称且初始全死的列 $x = a$ 永久为死（非沟槽邻居成对相等，总活邻为偶数 $\neq 3$）；
   - 在任意 $M \times M$ 周期平铺环面（$M \ge 2R+1$）上，黑洞模式必须在**某个统一有限时刻 $T$ 彻底清零整个平面**——与定理 1（有限支撑永不有限步全灭）形成尖锐对照！
4. **高度 $\le 3$ 与宽度 $\le 3$ 无黑洞模式定理（`no_height3_blackHole_pattern`, `no_width3_blackHole_pattern`）**：
   构造垂直周期 $P=3$ 且关于半整数垂直轴 $x = 2.5$ 偶对称的 **15 态 `2×2` 方块防火墙不变式 `WallP3Inv`**：
   - 列 $x=2, 3$ 放置一列垂直周期为 3 的 `2×2` 方块（$y \equiv 0, 1 \pmod 3$ 为活，$y \equiv 2 \pmod 3$ 为死）；
   - 列 $x=1$ 恒为全死缓冲带 `000`；
   - 列 $x=0$ 的三格活细胞数永不等于 $1$（因此 $x=1$ 任一格从 $x=0$ 至多看到 $0$ 或 $2$ 个活邻，结合 $x=2$ 的 $2$ 个活邻，总活邻数为 $2$ 或 $4$ 或 $5 \neq 3$，绝不可能诞生！）；
   - 关键代数机理：环图 $C_3 = K_3$ 为完全图，左方对手列 $x=-1$ 无论取何值，列 $x=0$ 的三格均看到完全相同的对手活邻数，从而不可能诞生单个孤立活细胞。
   将任意高度 $\le 3$（长度任意大！）的种子嵌入 $x \le -1$ 并按周期 3 延拓，其永不可能消灭 $x=2$ 处的方块。由 $D_4$ 90° 旋转即得宽度 $\le 3$ 不存在性。
5. **45° 主/反对角带宽 $\le 3$ 无黑洞模式定理（`no_diagMinus3_blackHole_pattern`, `no_diagPlus3_blackHole_pattern`）**：
   发现并形式化了一个极其简洁的 **1 态静态「浴盆（Tub）」对角大坝不变式 `DiagH3Inv`**：
   - 沿 $(4, -4)$ 周期（即 $x-y$ 周期 8）且关于 $x-y=0$（及 $x-y=4$）偶对称，使两条对角沟槽 $x-y=0, 4$ 永久全死；
   - 在斜通道 $1 \le x - y \le 3$ 的后半带 $x + y \ge 1$ 中，仅于 $(4, 3), (5, 4)$ 放置两格活细胞（与其关于 $x-y=0$ 的镜像 $(3,4), (4,5)$ 组成标准 4 格静物 Tub）；
   - 通道咽喉 $x + y = 1$ 仅有两点 $(1, 0)$ 与 $(2, -1)$，由于两侧被死沟槽夹紧，它们各自从自由区 $x + y \le 0$ 最多只能看到 **2 个活邻居**，因此在 `B3/S23` 下**绝不可能被对手点亮**！
   - 由此将任意对角带宽 $\le 3$（沿 45° 方向长度任意大！）的种子嵌入 $x + y \le 0$，Tub 永存。经 $D_4$ 旋转同时排除反对角带宽 $\le 3$。
6. **康托空间 Baire 纲一致永久死核归约定理（`blackHole_has_uniform_dead_core`）**：
   在纯 Lean 4 核心库中直接构造康托空间巢状柱集对角化极限，证明：若存在黑洞模式 `seed`，则对任意半径 $K$，必存在 `seed` 的某个有限扩张 `boxSeed R' base` 与**统一时刻 $T$**，使得对**所有**外部背景 $c$、所有 $t \ge T$ 与所有 $p \in [-K, K]^2$ 恒有 `evolve c t p = false`。
7. **三值 Kleene 逻辑 $c/2$ 必然侵蚀定理（`kleene3_erosion_half_c`）**：
   定义标准三值逻辑 `{dead, alive, unknown}` 下的单调扩展 `triStep`，证明若左半平面 $x < 0$ 未知，则第 $2k$ 代时全部 $x < k$ 必退化为 `unknown`，表明仅靠逐点三值区间传播无法证明任何死核或超稳定盾牌。

---

## 四、随机汤（Random-Soup）遍历理论（[IceNineLife/RandomSoupErgodic.lean](../IceNineLife/RandomSoupErgodic.lean)）

为研究经典 `Bernoulli(p)` 随机汤（$0 < p < 1$）上的概率型 IceNine，我们不引入任何额外公理，而是用 Lean 结构体 `SublatticeErgodicProb` 与 `ShiftZeroDensityProb` 精确封装标准 Borel 概率测度接口（全支撑柱集、$\mathbb{Z}^2$-平移不变性、有限指标子格遍历性、$\sigma$-次可加性与 Fubini + 有界收敛导出的平移零密度期望性质），并形式化证明：

1. **Borel 可测性基石**：
   - `meas_evolve_cell`：任意代次单格状态是 Borel 集；
   - `meas_eventuallyDeadEverywhere`：全平面最终消亡事件是 Borel 集；
   - `meas_countList_le` / `meas_hasZeroDensity`：有限盒计数上界与渐近零密度事件是 Borel 集；
   - `meas_convergesToFixed` / `meas_polycrystallinePeriodicHull`：零密度单晶与多晶外包事件均是 Borel 集。
2. **随机汤真空 IceNine 严格 0-1 律（`randomSoup_vacuum_zero_one_law`）**：
   对任意有限种子 `seed`，`seed` 以正概率清零随机汤 $\iff$ `seed` 以条件概率 1 清零随机汤 $\iff$ 未加种子的纯随机汤本身以概率 1 处处最终消亡。
3. **单晶零密度周期晶体/琼脂随机汤零概率定理（`no_randomSoup_periodic_iceNine`）**：
   设 $A$ 为任意非空空间-时间周期晶体/琼脂（周期 $P_x, P_y, P_t > 0$）。全部允许 $D_4$、平移与双向时间相位的拷贝归约为至多 $8 P_x P_y P_t$ 个规范轨道元素 `orbitParams`；若并集非零测，则必存在单一轨道元素 $B$ 非零测。$B$ 在正方形子格 $(P, 0), (0, P)$（$P = P_x P_y$）下不变，由子格遍历性必为**全测**；对其施加单位平移 $(1,0)$ 与 $(0,1)$ 并取三者交集，存在单一见证格局 $c$ 在零密度坏点外同时收敛于 $B$ 及其单位平移；再取半径 $P+2$ 洁净盒并用时间周期性与 `step_uniform_neighborhood` 推出 $B \equiv \text{false}$，矛盾！
4. **多晶零密度晶界周期晶体随机汤零概率定理（`no_randomSoup_polycrystalline_periodic_iceNine`）**：
   进一步允许**无穷多个错位晶畴与渐近密度为 0 的永久晶界、位错和缺陷**：证明整个多晶收敛事件完全落入显式 Borel 外包 `PolycrystallinePeriodicHull` 内；若该外包非零测，则对每个盒半径 $K$，不满足单晶洁净盒的事件几乎处处具有移位零密度，由平移零密度期望定理迫使每个 $K$ 的洁净盒概率为 1；取可数交并由有限轨道单调鸽巢引理退化为全局无缺陷单晶收敛，与定理 3 矛盾！

---

## 五、原创计算实验记录（非 Lean 内核依赖）

在探索一般黑洞模式与超稳定构型的过程中，我们编写了独立的 C++ 与 Python-SAT（CaDiCaL 1.9.5）研究程序，获得以下实验结论（**明确声明：以下结果属于计算探索证据，未作为公理引入任何 Lean 证明**）：

1. **全部 65,536 个 $4\times 4$ 构型的有限支撑全灭验证**：
   针对全部 $2^{16} = 65,536$ 个 $4\times 4$ 局部构型搜索有限支撑清零外部环：空外部清零 20,741 个，1 格边框清零 3,186 个，2 格实心边框清零 36,854 个，79 个随机薄环清零剩余全部 4,755 个，**剩余 0 个**。结合 Lean 定理 `blackHole_finiteSupport_never_dies`，在计算上排除了全部 $4\times 4$ 黑洞模式与 $4\times 4$ 超稳定构型（同时测试了 $9\times 9$ 3×3 方块阵/实心/竖条纹，均被厚度 2–3 边框清零；$15\times 15$ 25 方块阵在 60 次随机尝试中尚未被清零）。
2. **CEGAR-SAT 局部死核/活核精确边界**：
   - 半平面 2 步详尽枚举（$32,768 \times 1,024$）：距边界 $d=1$ 在 $t=2$ 处 0 个防守构型能强制 0 或 1（对手 100% 控制单点）；
   - 半平面 $d=2, T=2$：存在强制 0（实心过挤）与强制 1 构型；$d=2, T=3$：存在强制 0（与 Kleene $c/2$ 速度 $T=2d-1$ 吻合）；
   - $3\times 3$ 盒（$R=1$）：在 $T=2, 3, 4$ 均无强制中心 0 或 1 的构型；
   - $5\times 5$ 盒（$R=2$）：$T=3$ 强制 0 存在（全活过挤壳），**$T=3$ 强制 1 为 UNSAT**（38 轮 CEGAR，311 秒）。
3. **高宽度反应式防火墙最大不动点（GFP）大范围扫描**：
   - 正交周期 $P \in \{1, 2, 4, 5, 6\}$ 全部 8 种上下/右边界组合（至 $W \times H \le 24$）：**GFP 全部为空**，存活时间随宽度 $W$ 近似线性消亡（$\sim 1.5W$ 至 $2W$ 步）；
   - 扭曲柱面 $(1,3), (2,3), (1,4)$（至 $W=6$）：**GFP 全部为空**；
   - $D_4$ 八重对称核（奇中心至 $11\times 11$，偶中心至 $12\times 12$）与 $C_4$ 偶中心核（至 $8\times 8$）：**GFP 全部为空**（代数原因：偶中心 $(0.5, 0.5)$ 处活邻数 $n = 3 b_{0,0} + 4 b_{1,0} + b_{1,1}$，一旦中心死亡后 $4 b_{1,0} + b_{1,1}$ 永不等于 $3$，无法重生）。
   - **结构性机理对比**：正是因为 $P=3$ 时 $C_3 = K_3$ 为完全图，以及 45° $H=3$ 咽喉处受限于 $\le 2$ 个对手邻居，这两个低维窗口才存在精确防火墙；一旦宽度 $\ge 4$，对手即可通过局部 `1110...` 精准诞生单细胞打破对称性。
4. **纵向常值退化（Wolfram Rule 22）**：
   纵向常值 `B3/S23` 精确退化为一维 Rule 22，其中全 1 态并非伊甸园（`110000... → 001001... → 111111... → 000000...`），说明一维高密度脉冲可经 3 步瞬间清空。

---

## 六、尚未解决的核心开放边界与欠缺的关键引理

本着严格的数学诚实原则，我们将当前距离彻底解决两大公开问题还缺少的精确数学环节明确列出：

1. **核心开放问题 A：一般任意尺寸对抗性黑洞模式与超稳定构型的存在性**
   - **当前精确归约（已形式化 `blackHole_has_uniform_dead_core`）**：
     否定任意对抗性黑洞模式，严格等价于证明如下**任意初态可重燃引理（Re-ignition Lemma）**：
     > 对任意有限盒构型 $P_1$ 与任意时刻 $T_1 \in \mathbb{N}$，存在匹配 $P_1$ 的无限外部背景 $c$ 与某个时刻 $t \ge T_1$，使得 $\text{evolve}(c, t)(0, 0) = \text{true}$。
   - **主要障碍**：
     - 反应式对称/小周期防火墙路线在高度 $\ge 4$ 时全部失效（GFP 为空）；
     - 若改为尝试构造“任意尺寸有限支撑外部清零器”（以利用已证的 `blackHole_finiteSupport_never_dies`），则需证明：**每个有限构型都存在某个有限外部围壳将其整体清零**（即不存在任何有限超稳定构型的更强有限版本），而这需要构造能穿透任意厚度的通用 `B3/S23` 侵蚀波或控制全局信息传递；
     - 反之，若要构造反例（证明黑洞或超稳定构型存在），目前最大的困难在于 `B3/S23` 缺乏易用的局域年龄比较/单向屏蔽门，任何已知静物墙在宽 $\ge 4$ 的对抗性边界下均易遭定制滑翔机/火花瓦解。
2. **核心开放问题 B：随机汤真空 0-1 值与正密度 Voronoi 多晶泡沫 IceNine**
   - **真空 0-1 值**：虽然 `randomSoup_vacuum_zero_one_law` 彻底排除了“种子改变随机汤灭绝概率”的可能，但证明 i.i.d. $\text{Bernoulli}(p)$ 汤在 `B3/S23` 中自发灭绝概率为 $0$（而非 $1$），缺少一个严格控制外部随机灰烬无法以概率 1 摧毁所有稀疏局部静物/振荡子的概率动力学引理。
   - **正密度 Voronoi 多晶泡沫**：当晶界自身具有正密度 $\Theta(1/M)$（而非零密度）且允许局部随机成核时，系统在遍历论上可以是 Bernoulli 位移的混合因子；因此纯遍历理论与周期平铺均无法给出一般性禁令，必须依赖 `B3/S23` 特有的局部碰撞规则与波前动力学分析。

---

## 七、公理与可信计算基审计

运行 [VerifyAxioms.lean](../VerifyAxioms.lean) 可由 Lean 4 内核逐一核验全部 41 条核心定理的底层公理依赖：

```bash
lake env lean VerifyAxioms.lean
```

全部定理仅依赖 Lean 4 内核的三条标准公理（或其子集）：
- `propext`（命题外延性）
- `Classical.choice`（选择公理）
- `Quot.sound`（商类型可靠性）

零 `sorryAx`、零自定义公理、零反射求值公理（`Lean.ofReduceBool`）。
