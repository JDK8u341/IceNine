# 详细证明导览与数学边界说明

本文档为 [IceNine](../README.md) 仓库中所有 Lean 4 形式化证明的中文数学导览，帮助读者在不逐行阅读战术细节的前提下，完整核验定义忠实性、推导链条与可信公理基础。

---

## 1. 标准康威生命游戏（B3/S23）的形式化模型

在 [IceNineLife/GameOfLife.lean](../IceNineLife/GameOfLife.lean) 中，标准二维无限平面生命游戏定义如下：

- **坐标格点**：`Coord := Int × Int`，即 $\mathbb{Z}^2$；
- **格局**：`Grid := Coord → Bool`，其中 `true` 表示活细胞，`false` 表示死细胞；
- **演化轨迹**：`Trajectory := Nat → Grid`，即第 $t \in \mathbb{N}$ 代对应的全局格局；
- **Moore 邻域活细胞计数** `liveNeighbors g p`：显式累加中心点 $p = (x, y)$ 周围 8 个邻居
  $$\{(x+\delta_x, y+\delta_y) \mid \delta_x, \delta_y \in \{-1, 0, 1\},\; (\delta_x, \delta_y) \neq (0, 0)\}$$
  的指示函数 `boolToNat` 之和；
- **局部转移规则 `lifeRule`**（标准 `B3/S23`）：
  - 活细胞在拥有 $2$ 或 $3$ 个活邻居时存活，否则死亡；
  - 死细胞在拥有恰好 $3$ 个活邻居时诞生，否则保持死亡；
- **同步单步演化 `step`** 与 **$t$ 代演化 `evolve`**：逐点同步更新，且 `evolve g 0 = g`，`evolve g (t + 1) = step (evolve g t)`。

我们首先建立了三条基础结构性质：
1. **平移等变性（`evolve_translate`）**：对任意平移向量 $v \in \mathbb{Z}^2$ 与代次 $t \in \mathbb{N}$，
   $$\text{evolve}(\text{translate}_v(g), t)(p) = \text{evolve}(g, t)(p + v)。$$
   由此立即得出空间周期保持定理 `evolve_preserves_period`：若初始格局具有空间周期 $v$，则所有后代均保持空间周期 $v$。
2. **$D_4$ 各向同性（[IceNineLife/Symmetry.lean](../IceNineLife/Symmetry.lean) 中的 `D4.step_d4_equivariant`）**：8 元二面体群 `D4`（恒等、90°/180°/270° 旋转、水平/垂直/主副对角线反射）与 `step` 严格交换。
3. **全一致 $3\times 3$ 邻域必灭引理（`step_uniform_neighborhood`）**：若 $p$ 的 $3\times 3$ 闭邻域（包含中心与全部 8 个 Moore 邻居）取相同布尔值 $b$：
   - 当 $b = \text{false}$ 时，活邻居数为 $0 \neq 3$，下一步中心为 `false`；
   - 当 $b = \text{true}$ 时，活邻居数为 $8 \notin \{2, 3\}$，下一步中心为 `false`。

---

## 2. 为什么必须区分“对抗性晶格化 IceNine”与“黑洞 / 随机汤”

在文献与社区讨论中，“IceNine”常被用于指代不同强度的概念，区分它们的数学边界至关重要：

### 2.1 对抗性晶格化型 IceNine（本项目严格证明不存在）

形式化定义见 [IceNineLife/Tiling.lean](../IceNineLife/Tiling.lean) 中的 `IsAdversarialIceNine`：

> 存在有限种子 `seed`（在任意有限坐标表 `seed.domain` 上指定细胞状态 `seed.state`）与目标轨迹 $A : \mathbb{N} \to \mathbb{Z}^2 \to \text{Bool}$，使得对**任意**在 `seed.domain` 上与 `seed.state` 一致的初始格局 $c$，均存在（可依赖于 $c$ 的）时间偏移 $\phi_1, \phi_2 \in \mathbb{N}$、对称变换 $g \in D_4$ 和空间平移 $v \in \mathbb{Z}^2$，满足：
> $$\forall x \in \mathbb{Z}^2,\; \exists T \in \mathbb{N},\; \forall t \ge T,\; \text{evolve}(c, t + \phi_1)(x) = A(t + \phi_2)(g(x) + v)。$$

这一定义极为宽松：
- 种子区域可以是任意有限形状，既可以是带死缓冲区的有限局部格局，也可以是纯活细胞集合（令 `state := fun _ => true`）；
- 不同外部背景可以诱导不同的旋转/镜像方向 $g$、不同的晶格平移相位 $v$，以及不同的超前或滞后时间相位 $\phi_2 - \phi_1 \in \mathbb{Z}$；
- 收敛仅要求逐点最终一致，不要求全局一致收敛速度。

即便如此宽松，我们在 `B3/S23` 中仍严格证明：**任何非消亡目标轨迹 $A$ 都不可能存在对抗性 IceNine**。

### 2.2 为什么同一论证不能（也不应）“证明”黑洞模式不存在

如果目标轨迹就是全死真空 $A \equiv \text{false}$，上述定义退化为**对抗性黑洞模式**（`IsBlackHolePattern`）：无论外部背景是什么，每个细胞最终都永久死亡。

- 我们的周期平铺论证此时不会产生矛盾，因为全死格局本身既处处空间常值，又在 `B3/S23` 下满足下一步仍为 `false`。
- 社区中常有人提出一种直觉反证：“等黑洞模式清出一大片死区后，在死区内部放一个 $2\times 2$ 方块（静物），由于黑洞已经过去，方块应当存活”。**这一论证在逻辑上是无效的**，因为经过 $T$ 步演化后的后代格局本身并不一定是黑洞模式，更不能保证内部不会被来自外部的回传信号重新清理。
- 事实上，元胞自动机学者 Ilkka Törmä 构造了一个显式的一维元胞自动机反例：该规则同时拥有有限静物与在线性时间内吞噬一切背景的有限黑洞模式（利用孤立态/伊甸园初始化器与年龄比较信号实现）。
- 因此，在标准 `B3/S23` 中，**黑洞模式是否存在**与**超稳定构型是否存在**（MathOverflow #132687）均属于当前尚未解决的公开数学问题；唯一能够不依赖未证猜想直接严格证明的全局关系，正是**二者的互斥性**。

---

## 3. 主定理 `adversarial_iceNine_eventually_dead` 的逐步推导

完整形式化证明位于 [IceNineLife/Tiling.lean](../IceNineLife/Tiling.lean) 与 [IceNineLife/IceNine.lean](../IceNineLife/IceNine.lean)，分为五步：

1. **有限包围盒（`exists_box_bound`）**
   对任意有限坐标列表 `seed.domain`，递归计算 $L^\infty$ 半径 `R := domainRadius seed.domain`，保证所有 $p \in \text{seed.domain}$ 均满足 $p \in [-R, R]^2$。

2. **模 $M$ 周期平铺（`wrapCoord` 与 `tiledGrid`）**
   对任意满足 $M \ge 2R + 1$ 的自然数 $M$，定义折叠函数：
   $$\text{wrapCoord}(R, M, z) = ((z + R) \bmod M) - R。$$
   由于当 $z \in [-R, R]$ 时有 $0 \le z + R \le 2R < M$，故 $\text{wrapCoord}(R, M, z) = z$；同时对任意整数 $z$ 有 $\text{wrapCoord}(R, M, z + M) = \text{wrapCoord}(R, M, z)$。
   因此令
   $$\text{tiledGrid}(R, M)(x, y) := \text{seed.state}(\text{wrapCoord}(R, M, x),\, \text{wrapCoord}(R, M, y))$$
   同时满足：
   - 在 `seed.domain` 上与 `seed.state` 完全一致（`tiledGrid_matches_seed`）；
   - 具有空间周期 $(M, 0)$ 与 $(0, M)$（`tiledGrid_periodic_x` / `tiledGrid_periodic_y`）。

3. **目标轨迹的最终 $M$-周期性（`eventually_periodic_x_of_tiling` / `eventually_periodic_y_of_tiling`）**
   将 `IsAdversarialIceNine` 应用于 `tiledGrid R M`，得到 $(\phi_1, \phi_2, g, v)$。对任意 $y \in \mathbb{Z}^2$，令原像 $x = g^{-1}(y - v)$，并取移位点 $x' = x + g^{-1}(M, 0)$。
   - 一方面，$g(x') + v = y + (M, 0)$；
   - 另一方面，由 `D4.apply_axis_x`，向量 $g^{-1}(M, 0)$ 必属于 $\{(\pm M, 0), (0, \pm M)\}$，而 `tiledGrid R M` 的每一代演化在这四个方向上都平移不变（`tiledGrid_evolve_d4_shift_x`）；
   - 因此对所有足够大的 $s$，有 $A(s, y + (M, 0)) = A(s, y)$。同理有 $A(s, y + (0, M)) = A(s, y)$。

4. **互质周期迫使 $3\times 3$ 邻域最终常值（`eventually_unit_shift_x` / `eventually_unit_shift_y` / `eventually_uniform_moore_neighborhood`）**
   分别取 $M_1 = 2R + 1$ 与 $M_2 = 2R + 2$：
   - 对 $y + (1, 0)$ 应用 $M_1$-周期性，得到足够大 $s$ 时 $A(s, y + (1, 0)) = A(s, y + (2R + 2, 0))$；
   - 对 $y$ 应用 $M_2$-周期性，得到足够大 $s$ 时 $A(s, y) = A(s, y + (2R + 2, 0))$；
   - 合并即得 $A(s, y + (1, 0)) = A(s, y)$，同理 $A(s, y + (0, 1)) = A(s, y)$。
   有限次拼接 $(\pm 1, 0)$ 与 $(0, \pm 1)$ 步长，即可得到单个有限阈值 $S$，使所有 $s \ge S$ 及所有 $\delta \in \{-1, 0, 1\}^2$ 都满足 $A(s, y + \delta) = A(s, y)$。

5. **应用 `B3/S23` 规则强制归零（`adversarial_iceNine_eventually_dead`）**
   取任意匹配 `seed` 的格局（最简单即取 `seed.state` 本身），得到其收敛参数 $(\phi_1, \phi_2, g, v)$。令 $x = g^{-1}(y - v)$。由于 $g \in D_4$ 保持 $[-1, 1]^2$（`D4.apply_unit_box`），当 $t$ 足够大时，$x$ 的全部 9 个 $3\times 3$ 邻域细胞在 `evolve seed.state (t + φ₁)` 中都等于同一个布尔值 $A(t + \phi_2, y)$。
   由 `step_uniform_neighborhood`，下一步中心细胞必为 `false`：
   $$A(t + 1 + \phi_2, y) = \text{evolve}(\text{seed.state}, t + 1 + \phi_1)(x) = \text{step}(\text{evolve}(\text{seed.state}, t + \phi_1))(x) = \text{false}。$$
   由此证明 $\forall y \in \mathbb{Z}^2,\; \exists S,\; \forall s \ge S,\; A(s, y) = \text{false}$。证毕。

---

## 4. 黑洞模式与超稳定构型的互斥证明

完整形式化位于 [IceNineLife/BlackHoleSuperstable.lean](../IceNineLife/BlackHoleSuperstable.lean)：

- **退化与等价性**：
  - `isBlackHolePattern_iff_vacuum_iceNine` 证明黑洞模式与真空目标 IceNine 严格等价；
  - `adversarial_iceNine_is_blackHole` 结合主定理证明**任何**对抗性 IceNine（不论原定目标 $A$ 为何）都自动成为黑洞模式。
- **半平面不相交拼接（`combineSeeds`）**：
  给定黑洞种子 $s_1$（落在 $[-R_1, R_1]^2$）与超稳定种子 $s_2$（落在 $[-R_2, R_2]^2$），定义合并格局：
  $$c(x, y) = \begin{cases} s_1.\text{state}(x, y), & x \le R_1, \\ s_2.\text{state}(x - (R_1 + R_2 + 1), y), & x > R_1。 \end{cases}$$
  - 对所有 $p \in s_1.\text{domain}$，因 $p_x \le R_1$，故 $c$ 匹配 $s_1$；
  - 对所有 $q \in s_2.\text{domain}$，因 $q_x \ge -R_2$，有 $q_x + (R_1 + R_2 + 1) \ge R_1 + 1 > R_1$，故 $\text{translate}_{(R_1 + R_2 + 1, 0)}(c)$ 匹配 $s_2$。
- **导出矛盾**：
  - 对广义超稳定（`IsSuperstablePattern`）与定点保护超稳定（`IsProtectedCellSuperstable`）：右移后的拷贝存在细胞 $y$ 无限次存活，由 `evolve_translate`，原格局 $c$ 在 $y + (R_1 + R_2 + 1, 0)$ 处无限次存活，与 $s_1$ 是黑洞模式矛盾；
  - 对有限窗口超稳定（`IsWindowSuperstable`，对应 Hamkins / Elkies 经典定义）：对有限列表 $W$ 归纳取各点死亡阈值的最大值 $T$（`eventually_dead_on_list`，纯构造性、无需经典鸽巢原理），在时刻 $T$ 整个窗口 $W$ 全灭，与窗口内每代至少有一活细胞矛盾。

---

## 5. 公理与可信计算基审计

运行 [VerifyAxioms.lean](../VerifyAxioms.lean) 可由 Lean 4 内核直接打印全部 15 个核心定理的公理依赖：

```bash
lake env lean VerifyAxioms.lean
```

所有定理的公理集合均严格限制为 Lean 4 内核的 3 条标准公理：
- `propext`（命题外延性）
- `Classical.choice`（选择公理）
- `Quot.sound`（商类型可靠性）

不包含任何 `sorryAx`、不包含任何自定义 `axiom`，也不依赖反射求值公理 `Lean.ofReduceBool`（未使用 `native_decide`）。
