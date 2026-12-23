# IceNine：康威生命游戏（B3/S23）中 IceNine 不存在性与黑洞/超稳定构型互斥性的 Lean 4 形式化证明

本项目使用 **Lean 4**（`v4.37.1`，纯核心库、零外部依赖）严格形式化证明了标准康威生命游戏（Conway's Game of Life，规则 `B3/S23`，定义在无限二维格点 $\mathbb{Z}^2$ 上）中关于 **IceNine**、**黑洞模式（Black Hole Pattern）** 与 **超稳定构型（Superstable Pattern）** 的核心定理。

- **零 `sorry`**：全部定理均由 Lean 4 内核完整检查通过；
- **零自定义公理 / 零 `native_decide`**：所有主定理仅依赖 Lean 4 的 3 条标准基础公理 `[propext, Classical.choice, Quot.sound]`；
- **零 Mathlib 依赖**：纯净编译仅需数秒即可完成全部形式化验证与公理审计。

---

## 一、数学背景与问题边界

在康威生命游戏社区中，“IceNine”源自 Dave Greene 的著名愚人节构想（典出冯内古特小说《猫的摇篮》中能将任意液态水结晶为固体的“九号冰”）。按精确数学定义拆分，相关问题分为两类截然不同的数学状态：

1. **对抗性晶格化型 IceNine（本项目严格证明：不存在）**
   是否存在有限区域上的初始种子 $P$ 与某个非空目标轨迹 $A : \mathbb{N} \to \mathbb{Z}^2 \to \text{Bool}$（例如任意非空静物、周期琼脂/条纹，乃至任意至少有一个细胞无限次存活的演化轨迹），使得对**任意**匹配种子 $P$ 的无限初始格局 $c$，整个平面最终逐点收敛到 $A$（**甚至允许随外部背景 $c$ 任意变化的空间平移 $v \in \mathbb{Z}^2$、$D_4$ 旋转/镜像对称 $g \in D_4$，以及双向整数时间偏移 $\phi_2 - \phi_1 \in \mathbb{Z}$**）？
   - **结论**：在标准 `B3/S23` 生命游戏中**严格不存在**。更强地，任何对抗性 IceNine 的目标轨迹必然在每个坐标上最终永久死亡，且该种子本身必然退化为对抗性黑洞模式。

2. **对抗性黑洞模式（目标为全死态）与随机汤概率型 IceNine（目前仍为国际未解公开问题）**
   - 若将目标放宽为“全死真空”（对抗性黑洞模式），或在随机汤/灰烬中以正概率无限扩张清场，这在 `B3/S23` 中均属于尚未解决的数学公开问题（与经典的“是否存在有限超稳定构型”问题密切相关；直觉上常见的“在死区内放置 2×2 方块”的反证法存在逻辑漏洞，已被 Ilkka Törmä 用一维元胞自动机反例证伪）。
   - 虽然二者的单独存在性尚未解决，但本项目在 Lean 4 中严格证明了：**对抗性黑洞模式（以及任意对抗性 IceNine）与超稳定构型（广义、定点保护型、有限窗口型）在 `B3/S23` 中严格互斥——二者不可能同时存在。**

更详尽的数学分析、逐步推导与反例说明请参阅中文证明文档：[docs/PROOF_OVERVIEW.md](docs/PROOF_OVERVIEW.md)。

---

## 二、核心形式化定理清单

| 模块文件 | 定理名称 | 数学含义 |
| --- | --- | --- |
| `IceNineLife/GameOfLife.lean` | `evolve_translate` | 标准 `B3/S23` 演化对任意二维空间平移满足等变性 |
| `IceNineLife/GameOfLife.lean` | `step_uniform_neighborhood` | 若某细胞及其 $3\times 3$ Moore 邻域全部状态一致（全死或全活），下一步该细胞必死 |
| `IceNineLife/Symmetry.lean` | `D4.step_d4_equivariant` | 标准 `B3/S23` 单步演化在 8 元二面体群 $D_4$ 下严格等变（各向同性） |
| `IceNineLife/IceNine.lean` | `adversarial_iceNine_eventually_dead` | **主定理**：任何对抗性 IceNine（允许 $D_4$ 对称、平移、双向时间偏移）的目标轨迹必然逐点归零 |
| `IceNineLife/IceNine.lean` | `no_nonvanishing_adversarial_iceNine` | 任何存在细胞无限次存活的非消亡轨迹均不存在对抗性 IceNine |
| `IceNineLife/IceNine.lean` | `no_nonempty_constant_iceNine` / `no_nonempty_stillLife_iceNine` | 任何非空静态格局（特别是任意非空静物）均不存在对抗性 IceNine |
| `IceNineLife/IceNine.lean` | `no_nonempty_periodic_agar_iceNine` | 任何非空周期琼脂/振荡子均不存在对抗性 IceNine |
| `IceNineLife/IceNine.lean` | `no_nonvanishing_strict_iceNine` | 严格固定目标（不允许对称与偏移）版本的不存在性推论 |
| `IceNineLife/BlackHoleSuperstable.lean` | `isBlackHolePattern_iff_vacuum_iceNine` | 对抗性黑洞模式 $\iff$ 以全死真空为目标的对抗性 IceNine |
| `IceNineLife/BlackHoleSuperstable.lean` | `adversarial_iceNine_is_blackHole` | 任意目标轨迹的对抗性 IceNine 都必然是黑洞模式 |
| `IceNineLife/BlackHoleSuperstable.lean` | `blackHole_and_superstable_mutually_exclusive` | 黑洞模式与广义超稳定构型互斥 |
| `IceNineLife/BlackHoleSuperstable.lean` | `blackHole_and_protectedCellSuperstable_mutually_exclusive` | 黑洞模式与定点保护型超稳定构型互斥 |
| `IceNineLife/BlackHoleSuperstable.lean` | `blackHole_and_windowSuperstable_mutually_exclusive` | 黑洞模式与有限窗口型超稳定构型互斥（纯构造性证明） |
| `IceNineLife/BlackHoleSuperstable.lean` | `adversarial_iceNine_and_superstable_mutually_exclusive` | 任意对抗性 IceNine 与超稳定构型互斥 |

---

## 三、证明核心思路简述

1. **$M\times M$ 周期平铺构造**：任意有限种子 `FiniteSeed` 都落在某个闭方框 $[-R, R]^2$ 内。对任意整数 $M \ge 2R + 1$，通过坐标取模映射 `wrapCoord` 将种子平铺到整个 $\mathbb{Z}^2$，得到同时匹配原种子且以 $(M,0)$、$(0,M)$ 为周期的初始格局 `tiledGrid`。
2. **对称性与周期传递**：由 `B3/S23` 的平移不变性，`tiledGrid` 在任意时刻 $t$ 均保持 $(\pm M, 0)$ 与 $(0, \pm M)$ 周期。由于 $D_4$ 中每个对称变换都将坐标轴向量映回这四个轴向向量之一，目标轨迹 $A$ 在足够大时刻必然具有水平与垂直周期 $M$。
3. **互质周期导出局部常值**：分别取互质周期 $M_1 = 2R + 1$ 与 $M_2 = 2R + 2$，由 $(2R+2) - (2R+1) = 1$ 推出目标轨迹 $A$ 在 $(1,0)$ 与 $(0,1)$ 方向最终平移不变；进而对任意坐标 $y$，存在时刻 $S$ 使 $y$ 的整个 $3\times 3$ Moore 邻域在 $A$ 中取值完全一致。
4. **`B3/S23` 全一致邻域必灭**：结合 $D_4$ 保持 $[-1,1]^2$ 邻域，原演化在对应点 $x$ 的 $3\times 3$ 邻域也最终完全一致；而在 `B3/S23` 规则下，全死邻域（0 活邻）无法出生、全活邻域（8 活邻）过度拥挤死亡，因此下一步必为 `false`，迫使 $A$ 最终在每个坐标永久归零。
5. **半平面不相交拼接导出互斥**：若同时存在黑洞种子 $s_1$（半径 $R_1$）与超稳定种子 $s_2$（半径 $R_2$），将 $s_1$ 置于左半平面 $x \le R_1$，将 $s_2$ 整体右移 $(R_1 + R_2 + 1, 0)$ 置于右半平面 $x > R_1$，由平移不变性立得矛盾。

---

## 四、目录结构

```text
IceNine/
├── LICENSE                                  # MIT 开源许可证
├── README.md                                # 中文项目总览（本文件）
├── lean-toolchain                           # 锁定 Lean 4 工具链版本 (v4.37.1)
├── lakefile.toml                            # Lake 构建配置
├── IceNineLife.lean                         # 库根模块入口
├── VerifyAxioms.lean                        # 全部主定理的 #print axioms 公理审计脚本
├── docs/
│   └── PROOF_OVERVIEW.md                    # 中文详细数学证明导览与问题边界说明
├── IceNineLife/
│   ├── GameOfLife.lean                      # 标准 B3/S23 生命游戏模型与基本引理
│   ├── Symmetry.lean                        # 8 元二面体群 D₄ 及其 B3/S23 等变性
│   ├── Tiling.lean                          # 有限种子、IceNine 定义与 M×M 周期平铺引理
│   ├── IceNine.lean                         # 对抗性晶格化 IceNine 不存在主定理与推论
│   └── BlackHoleSuperstable.lean            # 黑洞模式与各类超稳定构型互斥定理
└── .github/workflows/
    └── lean_action_ci.yml                   # GitHub Actions 自动编译与公理审计工作流
```

---

## 五、本地复现与公理审计

### 1. 环境准备

安装 [elan](https://github.com/leanprover/elan)（Lake 会根据 [lean-toolchain](lean-toolchain) 自动拉取 `leanprover/lean4:v4.37.1`）：

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
```

### 2. 全量编译验证

```bash
git clone https://github.com/JDK8u341/IceNine.git
cd IceNine
lake clean && lake build
```

### 3. 公理审计与零 `sorry` 检查

运行内置的公理审计脚本 [VerifyAxioms.lean](VerifyAxioms.lean)：

```bash
lake env lean VerifyAxioms.lean
```

预期全部 15 个定理仅输出 Lean 4 的 3 条标准公理：

```text
[propext, Classical.choice, Quot.sound]
```

同时可以扫描全部源码，确认没有任何 `sorry`、`axiom`、`admit` 或 `native_decide`：

```bash
rg -n '\b(sorry|axiom|admit|native_decide|unsafe|implemented_by|extern)\b' IceNineLife.lean IceNineLife/
```

---

## 六、开源协议

本项目采用 [MIT License](LICENSE) 开源许可协议。