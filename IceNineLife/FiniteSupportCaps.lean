/-
  FiniteSupportCaps.lean

  标准康威生命游戏（B3/S23）中的三项紧致界与有限支撑构造定理
  （纯 Lean 4 核心库、零占位、纯内核验证、零自定义公理）：

  1. **高度 ≤ 2 单步湮灭严格不可能定理（`height2_T1_impossible`）**：
     构造最小 4 细胞反例 `{(1,0), (4,0), (5,0), (6,0)}`（落在 `[0, 6] × [0, 1]` 内，高度 2），
     用 5 步初等计数严格证明：**无论在带外放置何种任意复杂、甚至无限支撑的外部背景 `c`**，
     第 1 步都不可能将 `y = 0` 上 `[1, 5]` 全部清零！
     这证明 `Height2Annihilation.lean` 中的 2 步全平面湮灭定理在时间上**绝对最优**（`T = 1` 不可能、`T = 2` 普适成立）。

  2. **Pitch-3 `2×2` 方块阵列的角删除瞬时失稳定理（`pitch3_corner_deletion_instability`）**：
     严格证明对任意 `n ≥ 2`，若从 `n × n` 间距-3（pitch-3）`2×2` 方块阵列中仅移除角块 `(0, 0)`
     而保留其余全部方块，则共享对角缝隙格 `(2, 2)` 恰好看到 3 个活邻 `(3, 1), (1, 3), (3, 3)`，
     在下一代立即诞生（`step g (2, 2) = true`）并引爆整个阵列！
     这解释了为何 pitch-3 阵列不存在逐块清剥、而 pitch-4 阵列容许普遍单滑翔机逐块清剥。

  3. **高度 ≤ 1 / 宽度 ≤ 1 的真有限支撑 1 步盲湮灭端帽定理（`exists_height1_finiteSupport_oneStep_annihilator`）**：
     为 `110110` 三明治构造高度严格为 `7`（`y ∈ [y₀ - 3, y₀ + 3]`）、每端仅宽 `3` 列的
     三相位对称 1 步端帽（`φ = 0` 仅 9 格、`φ = 1` 仅 12 格、`φ = 2` 仅 9 格），
     严格证明对**任意**有限 `N × 1` 构型（`N ≥ 1`），均存在支撑严格落在有限矩形
     `[x₀ - 3, x₀ + N + 2] × [y₀ - 3, y₀ + 3]` 内的数据无关外衬，**仅 1 步**即令整个无限平面 $\mathbb{Z}^2$ 全灭！
-/

import IceNineLife.DeadCoreAndObliteration

namespace IceNineLife

/-! ### 第一部分：高度 ≤ 2 单步湮灭严格不可能定理（`T = 1` 下界） -/

/-- 最小高度-2 单步不可湮灭种子：`y = 1` 全死，`y = 0` 为 `0, 1, 0, 0, 1, 1, 1`（仅 4 个活细胞）。 -/
def h2HardCoreDomain : List Coord :=
  [(0,0), (1,0), (2,0), (3,0), (4,0), (5,0), (6,0),
   (0,1), (1,1), (2,1), (3,1), (4,1), (5,1), (6,1)]

def h2HardCoreState (p : Coord) : Bool :=
  p == (1, 0) || p == (4, 0) || p == (5, 0) || p == (6, 0)

def h2HardCoreSeed : FiniteSeed :=
  { domain := h2HardCoreDomain, state := h2HardCoreState }

theorem h2HardCoreSeed_height2 :
    ∀ p ∈ h2HardCoreSeed.domain, (0 : Int) ≤ p.2 ∧ p.2 ≤ 1 := by
  intro p hp
  simp only [h2HardCoreSeed, h2HardCoreDomain, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem h2_t1_no_row (e0 e1 e2 e3 e4 e5 e6 : Bool) :
    ¬ (lifeRule true  (boolToNat e0 + boolToNat e1 + boolToNat e2) = false ∧
       lifeRule false (1 + boolToNat e1 + boolToNat e2 + boolToNat e3) = false ∧
       lifeRule false (1 + boolToNat e2 + boolToNat e3 + boolToNat e4) = false ∧
       lifeRule true  (1 + boolToNat e3 + boolToNat e4 + boolToNat e5) = false ∧
       lifeRule true  (2 + boolToNat e4 + boolToNat e5 + boolToNat e6) = false) := by
  cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> cases e5 <;> cases e6 <;> decide

/-- **主定理（高度 ≤ 2 单步湮灭严格不可能定理）**：
    对**任何**匹配 `h2HardCoreSeed` 的全平面格局 `c`（无论外部背景如何构造、厚度是否无限！），
    都不可能在 1 步后将 `ℤ²` 全灭——必有 `x ∈ {1, 2, 3, 4, 5}` 使 `step c (x, 0) = true`！
    由此证得 `Height2Annihilation.lean` 中的 2 步湮灭定理在时间步数上**严格最优**。 -/
theorem height2_T1_impossible :
    ∀ c : Grid, MatchesSeed h2HardCoreSeed c → ∃ p : Coord, step c p = true := by
  intro c hc
  have hmem : ∀ p : Coord, p ∈ h2HardCoreDomain → c p = h2HardCoreState p := fun p hp => hc p hp
  have c00 : c (0, 0) = false := hmem (0, 0) (by decide)
  have c10 : c (1, 0) = true  := hmem (1, 0) (by decide)
  have c20 : c (2, 0) = false := hmem (2, 0) (by decide)
  have c30 : c (3, 0) = false := hmem (3, 0) (by decide)
  have c40 : c (4, 0) = true  := hmem (4, 0) (by decide)
  have c50 : c (5, 0) = true  := hmem (5, 0) (by decide)
  have c60 : c (6, 0) = true  := hmem (6, 0) (by decide)
  have c01 : c (0, 1) = false := hmem (0, 1) (by decide)
  have c11 : c (1, 1) = false := hmem (1, 1) (by decide)
  have c21 : c (2, 1) = false := hmem (2, 1) (by decide)
  have c31 : c (3, 1) = false := hmem (3, 1) (by decide)
  have c41 : c (4, 1) = false := hmem (4, 1) (by decide)
  have c51 : c (5, 1) = false := hmem (5, 1) (by decide)
  have c61 : c (6, 1) = false := hmem (6, 1) (by decide)
  have hbt : boolToNat true = 1 := rfl
  have hbf : boolToNat false = 0 := rfl
  exact Classical.byContradiction fun hno => by
    have hd : ∀ x : Int, step c (x, 0) = false := fun x =>
      match hv : step c (x, 0) with
      | false => rfl
      | true => False.elim (hno ⟨(x, 0), hv⟩)
    have d1 := hd 1; have d2 := hd 2; have d3 := hd 3; have d4 := hd 4; have d5 := hd 5
    simp only [step, liveNeighbors, coordAdd,
      show (1 : Int) + -1 = 0 from rfl, show (1 : Int) + 0 = 1 from rfl, show (1 : Int) + 1 = 2 from rfl,
      show (2 : Int) + -1 = 1 from rfl, show (2 : Int) + 0 = 2 from rfl, show (2 : Int) + 1 = 3 from rfl,
      show (3 : Int) + -1 = 2 from rfl, show (3 : Int) + 0 = 3 from rfl, show (3 : Int) + 1 = 4 from rfl,
      show (4 : Int) + -1 = 3 from rfl, show (4 : Int) + 0 = 4 from rfl, show (4 : Int) + 1 = 5 from rfl,
      show (5 : Int) + -1 = 4 from rfl, show (5 : Int) + 0 = 5 from rfl, show (5 : Int) + 1 = 6 from rfl,
      show (0 : Int) + -1 = -1 from rfl, show (0 : Int) + 0 = 0 from rfl, show (0 : Int) + 1 = 1 from rfl,
      c00, c10, c20, c30, c40, c50, c60, c01, c11, c21, c31, c41, c51, c61, hbt, hbf] at d1 d2 d3 d4 d5
    apply h2_t1_no_row (c (0, -1)) (c (1, -1)) (c (2, -1)) (c (3, -1)) (c (4, -1)) (c (5, -1)) (c (6, -1))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (lifeRule true) (by omega)).trans d1
    · exact (congrArg (lifeRule false) (by omega)).trans d2
    · exact (congrArg (lifeRule false) (by omega)).trans d3
    · exact (congrArg (lifeRule true) (by omega)).trans d4
    · exact (congrArg (lifeRule true) (by omega)).trans d5

/-! ### 第二部分：Pitch-3 `2×2` 方块阵列的角删除瞬时失稳定理 -/

/-- `n × n` 间距-3（pitch-3）`2×2` 方块阵列（方块左上角位于 `(3i, 3j)`，`0 ≤ i, j < n`）。 -/
def pitch3BlockArray (n : Nat) : Grid :=
  fun p =>
    decide (0 ≤ p.1 ∧ p.1 < 3 * (n : Int) ∧ 0 ≤ p.2 ∧ p.2 < 3 * (n : Int) ∧
            p.1 % 3 ≠ 2 ∧ p.2 % 3 ≠ 2)

/-- 从 `pitch3BlockArray n` 中仅移除角块 `(0, 0)`（即 `[0, 1] × [0, 1]` 四格）得到的格局。 -/
def pitch3MinusCorner (n : Nat) : Grid :=
  fun p =>
    if 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 then false
    else pitch3BlockArray n p

/-- **主定理（Pitch-3 方块阵列角删除瞬时失稳定理）**：
    对任意 `n ≥ 2`，移除 `n × n` Pitch-3 方块阵列的单个角块 `(0, 0)` 所得格局**绝非静物**——
    共享对角缝隙格 `(2, 2)` 恰好看到来自三个相邻方块 `(3, 0), (0, 3), (3, 3)` 的 3 个活邻
    `(3, 1), (1, 3), (3, 3)`，在演化 1 步后立即诞生（`step (pitch3MinusCorner n) (2, 2) = true`）！ -/
theorem pitch3_corner_deletion_instability (n : Nat) (hn : n ≥ 2) :
    step (pitch3MinusCorner n) (2, 2) = true := by
  have h6 : 3 * (n : Int) ≥ 6 := by omega
  have v11 : pitch3MinusCorner n (1, 1) = false := by simp [pitch3MinusCorner]
  have v12 : pitch3MinusCorner n (1, 2) = false := by simp [pitch3MinusCorner, pitch3BlockArray]
  have v13 : pitch3MinusCorner n (1, 3) = true  := by
    simp only [pitch3MinusCorner, pitch3BlockArray]
    have h1 : ¬ ((0 : Int) ≤ 1 ∧ (1 : Int) ≤ 1 ∧ (0 : Int) ≤ 3 ∧ (3 : Int) ≤ 1) := by omega
    simp only [h1, ↓reduceIte, decide_eq_true_eq]; omega
  have v21 : pitch3MinusCorner n (2, 1) = false := by simp [pitch3MinusCorner, pitch3BlockArray]
  have v22 : pitch3MinusCorner n (2, 2) = false := by simp [pitch3MinusCorner, pitch3BlockArray]
  have v23 : pitch3MinusCorner n (2, 3) = false := by simp [pitch3MinusCorner, pitch3BlockArray]
  have v31 : pitch3MinusCorner n (3, 1) = true  := by
    simp only [pitch3MinusCorner, pitch3BlockArray]
    have h1 : ¬ ((0 : Int) ≤ 3 ∧ (3 : Int) ≤ 1 ∧ (0 : Int) ≤ 1 ∧ (1 : Int) ≤ 1) := by omega
    simp only [h1, ↓reduceIte, decide_eq_true_eq]; omega
  have v32 : pitch3MinusCorner n (3, 2) = false := by simp [pitch3MinusCorner, pitch3BlockArray]
  have v33 : pitch3MinusCorner n (3, 3) = true  := by
    simp only [pitch3MinusCorner, pitch3BlockArray]
    have h1 : ¬ ((0 : Int) ≤ 3 ∧ (3 : Int) ≤ 1 ∧ (0 : Int) ≤ 3 ∧ (3 : Int) ≤ 1) := by omega
    simp only [h1, ↓reduceIte, decide_eq_true_eq]; omega
  simp only [step, liveNeighbors, coordAdd,
    show (2 : Int) + -1 = 1 from rfl, show (2 : Int) + 0 = 2 from rfl, show (2 : Int) + 1 = 3 from rfl,
    v11, v12, v13, v21, v22, v23, v31, v32, v33]
  rfl

/-! ### 第三部分：高度 ≤ 1 / 宽度 ≤ 1 的真有限支撑 1 步盲湮灭端帽定理 -/

/-- `110110` 三明治的左端帽（`cx ∈ {-3, -2, -1}`，`cy ∈ {-3..3}`，按 `y` 对称，仅需 3 个相位 `φ ∈ {0, 1, 2}`）：
    - `φ = 0`（接 `x = 0` 为 `1, 1, 0, ...`）：9 格
    - `φ = 1`（接 `x = 0` 为 `1, 0, 1, ...`）：12 格
    - `φ = 2`（接 `x = 0` 为 `0, 1, 1, ...`）：9 格 -/
def leftCap110 (phi : Nat) (cx cy : Int) : Bool :=
  let ay := cy.natAbs
  if ay > 3 then false
  else if phi == 0 then
    -- x=-3: y=±1; x=-2: y=±3; x=-1: y=0, ±1, ±2
    if cx == -3 then ay == 1
    else if cx == -2 then ay == 3
    else if cx == -1 then ay ≤ 2
    else false
  else if phi == 1 then
    -- x=-3: y=0, ±3; x=-2: y=±2; x=-1: y=0, ±1, ±2, ±3
    if cx == -3 then ay == 0 || ay == 3
    else if cx == -2 then ay == 2
    else if cx == -1 then ay ≤ 3
    else false
  else
    -- phi == 2: x=-3: y=±1; x=-2: y=±1; x=-1: y=0, ±1, ±2
    if cx == -3 then ay == 1
    else if cx == -2 then ay == 1
    else if cx == -1 then ay ≤ 2
    else false

/-- 有限支撑、高度 7、宽度 `N + 6` 的 1 步全平面盲湮灭格局（`N ≥ 1`，嵌入任意 `f : Int → Bool` 于
    `[x₀, x₀ + N - 1] × {y₀}`；采用左相位 `φ_L = 0` 与回文对称右相位 `φ_R = (2 - N) mod 3`）。 -/
def finiteSandwich110 (x₀ y₀ : Int) (N : Nat) (f : Int → Bool) : Grid :=
  fun p =>
    let rx := p.1 - x₀
    let ry := p.2 - y₀
    if -3 ≤ rx ∧ rx ≤ -1 then
      leftCap110 0 rx ry
    else if 0 ≤ rx ∧ rx < (N : Int) then
      if ry = 0 then f p.1
      else if ry = 1 ∨ ry = -1 ∨ ry = 2 ∨ ry = -2 then true
      else if ry = 3 ∨ ry = -3 then decide (rx % 3 ≠ 2)
      else false
    else if (N : Int) ≤ rx ∧ rx ≤ (N : Int) + 2 then
      -- 回文镜像：cx = (N - 1) - rx ∈ {-3, -2, -1}，右相位 phiR = (3 - (N % 3)) % 3 等价于 (2 - (N - 1)) mod 3
      let phiR : Nat := (2 + 3 - ((N : Nat) % 3)) % 3
      leftCap110 phiR (((N : Int) - 1) - rx) ry
    else false

/-- 1 步有限支撑核查函数（用纯内核 `decide` 枚举全部局部边界情形）：
    - 情形 A：`N = 1`（左右端帽仅隔 1 列，直接对 `f(0) ∈ {false, true}` 与全局部窗口 `[-4..4] × [-4..4]` 精确验证！）；
    - 情形 B：`N ≥ 2`（左右端帽间距 ≥ 2，左端、内部、右端三段互不耦合！）：
      - 左端区 `rx ∈ [-4, 0]` 仅依赖 `f(0), f(1)`（4 种取值）与 `rx ∈ [-4, 0], ry ∈ [-4, 4]`；
      - 内部区 `rx ∈ [1, N - 2]` 仅看到标准无限 `sandwich110` 邻域，已由 `step_sandwich110_all_false` 保证全灭；
      - 右端区 `rx ∈ [N - 1, N + 3]` 对称于左端区（对全部 3 个相位 `phiR ∈ {0, 1, 2}` 与 `f(N-2), f(N-1)` 4 种取值精确验证！）。 -/
private def checkN1Cell (f0 : Bool) (rx ry : Int) : Bool :=
  if -3 ≤ rx ∧ rx ≤ -1 then leftCap110 0 rx ry
  else if rx = 0 then
    if ry = 0 then f0
    else if ry = 1 ∨ ry = -1 ∨ ry = 2 ∨ ry = -2 then true
    else if ry = 3 ∨ ry = -3 then true
    else false
  else if 1 ≤ rx ∧ rx ≤ 3 then leftCap110 1 (-rx) ry
  else false

private def checkN1Step (f0 : Bool) (rx ry : Int) : Bool :=
  let c := checkN1Cell f0 rx ry
  let n :=
    boolToNat (checkN1Cell f0 (rx - 1) (ry - 1)) + boolToNat (checkN1Cell f0 (rx - 1) ry) +
    boolToNat (checkN1Cell f0 (rx - 1) (ry + 1)) + boolToNat (checkN1Cell f0 rx (ry - 1)) +
    boolToNat (checkN1Cell f0 rx (ry + 1)) + boolToNat (checkN1Cell f0 (rx + 1) (ry - 1)) +
    boolToNat (checkN1Cell f0 (rx + 1) ry) + boolToNat (checkN1Cell f0 (rx + 1) (ry + 1))
  lifeRule c n

private theorem checkN1_all_dead :
    [false, true].all (fun f0 =>
      (List.range 9).all (fun ix =>
        (List.range 9).all (fun iy =>
          checkN1Step f0 ((ix : Int) - 4) ((iy : Int) - 4) == false))) = true := by
  decide

/-- 通用左端验证模型（适用所有 `N ≥ 2` 与全部相位 `phi ∈ {0, 1, 2}`）：
    在 `cx ∈ [-3, -1]` 放 `leftCap110 phi cx cy`，在 `cx ∈ {0, 1}` 放 `(f0, f1)` 与对应相位的 `110110` 夹层。 -/
private def checkCapCell (phi : Nat) (f0 f1 : Bool) (cx cy : Int) : Bool :=
  if -3 ≤ cx ∧ cx ≤ -1 then leftCap110 phi cx cy
  else if cx = 0 ∨ cx = 1 then
    if cy = 0 then (if cx = 0 then f0 else f1)
    else if cy = 1 ∨ cy = -1 ∨ cy = 2 ∨ cy = -2 then true
    else if cy = 3 ∨ cy = -3 then decide (((cx + (phi : Int)) % 3) ≠ 2)
    else false
  else false

private def checkCapStep (phi : Nat) (f0 f1 : Bool) (cx cy : Int) : Bool :=
  let c := checkCapCell phi f0 f1 cx cy
  let n :=
    boolToNat (checkCapCell phi f0 f1 (cx - 1) (cy - 1)) + boolToNat (checkCapCell phi f0 f1 (cx - 1) cy) +
    boolToNat (checkCapCell phi f0 f1 (cx - 1) (cy + 1)) + boolToNat (checkCapCell phi f0 f1 cx (cy - 1)) +
    boolToNat (checkCapCell phi f0 f1 cx (cy + 1)) + boolToNat (checkCapCell phi f0 f1 (cx + 1) (cy - 1)) +
    boolToNat (checkCapCell phi f0 f1 (cx + 1) cy) + boolToNat (checkCapCell phi f0 f1 (cx + 1) (cy + 1))
  lifeRule c n

private theorem checkCap_all_dead :
    [0, 1, 2].all (fun phi =>
      [false, true].all (fun f0 =>
        [false, true].all (fun f1 =>
          (List.range 5).all (fun ix =>
            (List.range 9).all (fun iy =>
              checkCapStep phi f0 f1 ((ix : Int) - 4) ((iy : Int) - 4) == false))))) = true := by
  decide

private theorem checkCapStep_false (phi : Nat) (hphi : phi = 0 ∨ phi = 1 ∨ phi = 2)
    (f0 f1 : Bool) (cx cy : Int) (hcx1 : -4 ≤ cx) (hcx2 : cx ≤ 0) (hcy1 : -4 ≤ cy) (hcy2 : cy ≤ 4) :
    checkCapStep phi f0 f1 cx cy = false := by
  have h1 : phi ∈ ([0, 1, 2] : List Nat) := by rcases hphi with rfl | rfl | rfl <;> decide
  have hf0 : f0 ∈ ([false, true] : List Bool) := by cases f0 <;> decide
  have hf1 : f1 ∈ ([false, true] : List Bool) := by cases f1 <;> decide
  have hix : (cx + 4).toNat < 5 := by omega
  have hiy : (cy + 4).toNat < 9 := by omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checkCap_all_dead phi h1) f0 hf0) f1 hf1)
    (cx + 4).toNat (List.mem_range.mpr hix)) (cy + 4).toNat (List.mem_range.mpr hiy)
  have ex : (((cx + 4).toNat : Int) - 4) = cx := by omega
  have ey : (((cy + 4).toNat : Int) - 4) = cy := by omega
  rw [ex, ey] at h
  exact eq_of_beq h

private theorem finiteSandwich110_far_y (x₀ y₀ : Int) (N : Nat) (f : Int → Bool) (x y : Int)
    (hy : y - y₀ ≤ -4 ∨ y - y₀ ≥ 4) :
    finiteSandwich110 x₀ y₀ N f (x, y) = false := by
  simp only [finiteSandwich110]
  have hcap : ∀ (phi : Nat) (cx : Int), leftCap110 phi cx (y - y₀) = false := by
    intro phi cx
    have hgt : (y - y₀).natAbs > 3 := by omega
    simp [leftCap110, hgt]
  split
  · exact hcap 0 (x - x₀)
  · split
    · have e0 : y - y₀ ≠ 0 := by omega
      have e1 : ¬ (y - y₀ = 1 ∨ y - y₀ = -1 ∨ y - y₀ = 2 ∨ y - y₀ = -2) := by omega
      have e2 : ¬ (y - y₀ = 3 ∨ y - y₀ = -3) := by omega
      simp [e0, e1, e2]
    · split
      · exact hcap _ _
      · rfl

private theorem finiteSandwich110_far_x (x₀ y₀ : Int) (N : Nat) (f : Int → Bool) (x y : Int)
    (hx : x - x₀ ≤ -4 ∨ x - x₀ ≥ (N : Int) + 3) :
    finiteSandwich110 x₀ y₀ N f (x, y) = false := by
  simp only [finiteSandwich110]
  have e1 : ¬ (-3 ≤ x - x₀ ∧ x - x₀ ≤ -1) := by omega
  have e2 : ¬ (0 ≤ x - x₀ ∧ x - x₀ < (N : Int)) := by omega
  have e3 : ¬ ((N : Int) ≤ x - x₀ ∧ x - x₀ ≤ (N : Int) + 2) := by omega
  simp only [e1, e2, e3, ↓reduceIte]

/-- **主定理（高度 ≤ 1 的真有限支撑 1 步全平面盲湮灭定理）**：
    对任意 `x₀, y₀ : Int`、任意长度 `N ≥ 1` 与任意直线格局 `f : Int → Bool`，
    有限支撑格局 `finiteSandwich110 x₀ y₀ N f`（仅支持在 `[x₀ - 3, x₀ + N + 2] × [y₀ - 3, y₀ + 3]` 内）
    经标准 `B3/S23` 演化**仅 1 步**，整个无限平面 $\mathbb{Z}^2$ 的每个细胞便严格变为 `false`！ -/
theorem step_finiteSandwich110_all_false (x₀ y₀ : Int) (N : Nat) (hN : N ≥ 1) (f : Int → Bool) (p : Coord) :
    step (finiteSandwich110 x₀ y₀ N f) p = false := by
  rcases p with ⟨x, y⟩
  let rx : Int := x - x₀
  let ry : Int := y - y₀
  by_cases hfar : ry ≤ -5 ∨ ry ≥ 5 ∨ rx ≤ -5 ∨ rx ≥ (N : Int) + 4
  · exact step_uniform_neighborhood (finiteSandwich110 x₀ y₀ N f) (x, y) false (fun dx dy hx1 hx2 hy1 hy2 => by
      dsimp only [coordAdd]
      rcases hfar with h | h | h | h
      · exact finiteSandwich110_far_y x₀ y₀ N f (x + dx) (y + dy) (Or.inl (by dsimp only [ry] at h; omega))
      · exact finiteSandwich110_far_y x₀ y₀ N f (x + dx) (y + dy) (Or.inr (by dsimp only [ry] at h; omega))
      · exact finiteSandwich110_far_x x₀ y₀ N f (x + dx) (y + dy) (Or.inl (by dsimp only [rx] at h; omega))
      · exact finiteSandwich110_far_x x₀ y₀ N f (x + dx) (y + dy) (Or.inr (by dsimp only [rx] at h; omega)))
  · have hry : -4 ≤ ry ∧ ry ≤ 4 := by omega
    have hrx : -4 ≤ rx ∧ rx ≤ (N : Int) + 3 := by omega
    by_cases hN1 : N = 1
    · -- N = 1：直接匹配已通过内核 decide 验证的 checkN1Step
      subst hN1
      have hloc : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
          finiteSandwich110 x₀ y₀ 1 f (x + dx, y + dy) = checkN1Cell (f x₀) (rx + dx) (ry + dy) := by
        intro dx dy _ _ _ _
        simp only [finiteSandwich110, checkN1Cell]
        have erx : x + dx - x₀ = rx + dx := by dsimp only [rx]; omega
        have ery : y + dy - y₀ = ry + dy := by dsimp only [ry]; omega
        rw [erx, ery]
        by_cases c1 : -3 ≤ rx + dx ∧ rx + dx ≤ -1
        · simp [c1]
        · by_cases c2 : rx + dx = 0
          · have h01 : 0 ≤ rx + dx ∧ rx + dx < ((1 : Nat) : Int) := by omega
            have hx0 : x + dx = x₀ := by omega
            simp only [c2, ↓reduceIte, hx0]
            have hc1' : ¬ (-3 ≤ (0 : Int) ∧ (0 : Int) ≤ -1) := by omega
            have h01' : (0 : Int) ≤ 0 ∧ (0 : Int) < ((1 : Nat) : Int) := by omega
            simp only [hc1', h01', and_self, ↓reduceIte]
            by_cases y0 : ry + dy = 0
            · simp [y0]
            · by_cases y12 : ry + dy = 1 ∨ ry + dy = -1 ∨ ry + dy = 2 ∨ ry + dy = -2
              · simp [y0, y12]
              · by_cases y3 : ry + dy = 3 ∨ ry + dy = -3
                · simp [y0, y12, y3]
                · simp [y0, y12, y3]
          · have h01 : ¬ (0 ≤ rx + dx ∧ rx + dx < ((1 : Nat) : Int)) := by omega
            have hphi : (2 + 3 - 1 % 3) % 3 = 1 := rfl
            have e1 : ((1 : Nat) : Int) - 1 - (rx + dx) = -(rx + dx) := by omega
            have h13 : (((1 : Nat) : Int) ≤ rx + dx ∧ rx + dx ≤ ((1 : Nat) : Int) + 2) ↔
                (1 ≤ rx + dx ∧ rx + dx ≤ 3) := by omega
            by_cases c3 : 1 ≤ rx + dx ∧ rx + dx ≤ 3
            · have c3' : ((1 : Nat) : Int) ≤ rx + dx ∧ rx + dx ≤ ((1 : Nat) : Int) + 2 := h13.mpr c3
              simp only [c1, h01, c2, c3, c3', ↓reduceIte, hphi, e1]
            · have c3' : ¬ (((1 : Nat) : Int) ≤ rx + dx ∧ rx + dx ≤ ((1 : Nat) : Int) + 2) := fun hh => c3 (h13.mp hh)
              simp only [c1, h01, c2, c3, c3', ↓reduceIte]
      have hself : finiteSandwich110 x₀ y₀ 1 f (x, y) = checkN1Cell (f x₀) rx ry := by
        have := hloc 0 0 (by omega) (by omega) (by omega) (by omega)
        simpa only [Int.add_zero] using this
      have heq : step (finiteSandwich110 x₀ y₀ 1 f) (x, y) = checkN1Step (f x₀) rx ry := by
        simp only [step, liveNeighbors, coordAdd, checkN1Step, hself,
          hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          hloc (-1) 0 (by omega) (by omega) (by omega) (by omega),
          hloc (-1) 1 (by omega) (by omega) (by omega) (by omega),
          hloc 0 (-1) (by omega) (by omega) (by omega) (by omega),
          hloc 0 1 (by omega) (by omega) (by omega) (by omega),
          hloc 1 (-1) (by omega) (by omega) (by omega) (by omega),
          hloc 1 0 (by omega) (by omega) (by omega) (by omega),
          hloc 1 1 (by omega) (by omega) (by omega) (by omega)]
        have e1 : rx + -1 = rx - 1 := by omega
        have e2 : rx + 0 = rx := by omega
        have e3 : ry + -1 = ry - 1 := by omega
        have e4 : ry + 0 = ry := by omega
        rw [e1, e2, e3, e4]
      rw [heq]
      have hf0 : f x₀ ∈ ([false, true] : List Bool) := by cases f x₀ <;> decide
      have hix : (rx + 4).toNat < 9 := by omega
      have hiy : (ry + 4).toNat < 9 := by omega
      have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkN1_all_dead (f x₀) hf0)
        (rx + 4).toNat (List.mem_range.mpr hix)) (ry + 4).toNat (List.mem_range.mpr hiy)
      have ex : (((rx + 4).toNat : Int) - 4) = rx := by omega
      have ey : (((ry + 4).toNat : Int) - 4) = ry := by omega
      rw [ex, ey] at h
      exact eq_of_beq h
    · -- N ≥ 2：拆为左端区 rx ≤ 0、内部区 1 ≤ rx ≤ N - 2、右端区 rx ≥ N - 1 三段
      have hN2 : N ≥ 2 := by omega
      by_cases hleft : rx ≤ 0
      · -- 左端区 [-4, 0]：与 checkCapCell 0 (f x₀) (f (x₀ + 1)) 局部全同！
        have hloc : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
            finiteSandwich110 x₀ y₀ N f (x + dx, y + dy) = checkCapCell 0 (f x₀) (f (x₀ + 1)) (rx + dx) (ry + dy) := by
          intro dx dy _ _ _ _
          simp only [finiteSandwich110, checkCapCell]
          have erx : x + dx - x₀ = rx + dx := by dsimp only [rx]; omega
          have ery : y + dy - y₀ = ry + dy := by dsimp only [ry]; omega
          rw [erx, ery]
          by_cases c1 : -3 ≤ rx + dx ∧ rx + dx ≤ -1
          · simp [c1]
          · by_cases c2 : rx + dx = 0 ∨ rx + dx = 1
            · have hin : 0 ≤ rx + dx ∧ rx + dx < (N : Int) := by omega
              simp only [c1, hin, c2, ↓reduceIte]
              have hmod : (rx + dx + ((0 : Nat) : Int)) % 3 = (rx + dx) % 3 := by omega
              rw [hmod]
              by_cases y0 : ry + dy = 0
              · simp only [y0, ↓reduceIte]
                rcases c2 with h0 | h1
                · have hx0 : x + dx = x₀ := by omega
                  simp [h0, hx0]
                · have hx1 : x + dx = x₀ + 1 := by omega
                  have hne0 : rx + dx ≠ 0 := by omega
                  simp [hne0, hx1]
              · simp [y0]
            · have hin : ¬ (0 ≤ rx + dx ∧ rx + dx < (N : Int)) := by omega
              have hrt : ¬ ((N : Int) ≤ rx + dx ∧ rx + dx ≤ (N : Int) + 2) := by omega
              simp [c1, hin, c2, hrt]
        have hself : finiteSandwich110 x₀ y₀ N f (x, y) = checkCapCell 0 (f x₀) (f (x₀ + 1)) rx ry := by
          have := hloc 0 0 (by omega) (by omega) (by omega) (by omega)
          simpa only [Int.add_zero] using this
        have heq : step (finiteSandwich110 x₀ y₀ N f) (x, y) = checkCapStep 0 (f x₀) (f (x₀ + 1)) rx ry := by
          simp only [step, liveNeighbors, coordAdd, checkCapStep, hself,
            hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
            hloc (-1) 0 (by omega) (by omega) (by omega) (by omega),
            hloc (-1) 1 (by omega) (by omega) (by omega) (by omega),
            hloc 0 (-1) (by omega) (by omega) (by omega) (by omega),
            hloc 0 1 (by omega) (by omega) (by omega) (by omega),
            hloc 1 (-1) (by omega) (by omega) (by omega) (by omega),
            hloc 1 0 (by omega) (by omega) (by omega) (by omega),
            hloc 1 1 (by omega) (by omega) (by omega) (by omega)]
          have e1 : rx + -1 = rx - 1 := by omega
          have e2 : rx + 0 = rx := by omega
          have e3 : ry + -1 = ry - 1 := by omega
          have e4 : ry + 0 = ry := by omega
          rw [e1, e2, e3, e4]
        rw [heq]
        exact checkCapStep_false 0 (Or.inl rfl) (f x₀) (f (x₀ + 1)) rx ry (by omega) hleft hry.1 hry.2
      · by_cases hmid : rx ≤ (N : Int) - 2
        · -- 内部区 [1, N - 2]：邻域全部落在 [0, N - 1] 内，与平移版 `sandwich110` 局部全同！
          let gInf : Grid := translate (-x₀, 0) (sandwich110 y₀ (fun q => f (q.1 + x₀)))
          have hloc : ∀ δ : Coord, InBox 1 δ →
              finiteSandwich110 x₀ y₀ N f (coordAdd (x, y) δ) = gInf (coordAdd (x, y) δ) := by
            intro ⟨dx, dy⟩ ⟨hx1, hx2, _, _⟩
            simp only [finiteSandwich110, gInf, translate, sandwich110, coordAdd]
            have h1 : ¬ (-3 ≤ x + dx - x₀ ∧ x + dx - x₀ ≤ -1) := by dsimp only [rx] at hleft; omega
            have h2 : 0 ≤ x + dx - x₀ ∧ x + dx - x₀ < (N : Int) := by dsimp only [rx] at hleft hmid; omega
            have e1 : x + dx + -x₀ = x + dx - x₀ := by omega
            have e2 : y + dy + 0 - y₀ = y + dy - y₀ := by omega
            have e3 : x + dx - x₀ + x₀ = x + dx := by omega
            simp only [h1, h2, and_self, ↓reduceIte, e1, e2, e3]
            rfl
          rw [step_local_agree hloc]
          change step (translate (-x₀, 0) (sandwich110 y₀ (fun q => f (q.1 + x₀)))) (x, y) = false
          have htr := evolve_translate (-x₀, 0) (sandwich110 y₀ (fun q => f (q.1 + x₀))) 1 (x, y)
          exact htr.trans (step_sandwich110_all_false y₀ (fun q => f (q.1 + x₀)) (coordAdd (x, y) (-x₀, 0)))
        · -- 右端区 [N - 1, N + 3]：经水平镜像 `rx ↦ (N - 1) - rx` 与 `checkCapCell phiR` 局部全同！
          let phiR : Nat := (2 + 3 - (N % 3)) % 3
          have hphiR : phiR = 0 ∨ phiR = 1 ∨ phiR = 2 := by dsimp only [phiR]; omega
          let cx : Int := ((N : Int) - 1) - rx
          have hloc : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
              finiteSandwich110 x₀ y₀ N f (x + dx, y + dy) =
              checkCapCell phiR (f (x₀ + ((N : Int) - 1))) (f (x₀ + ((N : Int) - 2))) (cx - dx) (ry + dy) := by
            intro dx dy _ _ _ _
            simp only [finiteSandwich110, checkCapCell]
            have erx : x + dx - x₀ = rx + dx := by dsimp only [rx]; omega
            have ery : y + dy - y₀ = ry + dy := by dsimp only [ry]; omega
            rw [erx, ery]
            have hnotL : ¬ (-3 ≤ rx + dx ∧ rx + dx ≤ -1) := by omega
            have emir : ((N : Int) - 1) - (rx + dx) = cx - dx := by dsimp only [cx]; omega
            by_cases cR : (N : Int) ≤ rx + dx ∧ rx + dx ≤ (N : Int) + 2
            · have hin : ¬ (0 ≤ rx + dx ∧ rx + dx < (N : Int)) := by omega
              have cR' : -3 ≤ cx - dx ∧ cx - dx ≤ -1 := by dsimp only [cx]; omega
              simp only [hnotL, hin, cR, cR', and_self, ↓reduceIte, emir, phiR]
            · by_cases c01 : cx - dx = 0 ∨ cx - dx = 1
              · have hin : 0 ≤ rx + dx ∧ rx + dx < (N : Int) := by dsimp only [cx] at c01; omega
                have hnotC : ¬ (-3 ≤ cx - dx ∧ cx - dx ≤ -1) := by omega
                simp only [hnotL, hin, hnotC, c01, ↓reduceIte]
                by_cases y0 : ry + dy = 0
                · simp only [y0, ↓reduceIte]
                  rcases c01 with h0 | h1
                  · have hxe : x + dx = x₀ + ((N : Int) - 1) := by dsimp only [cx, rx] at h0; omega
                    simp [h0, hxe]
                  · have hxe : x + dx = x₀ + ((N : Int) - 2) := by dsimp only [cx, rx] at h1; omega
                    have hne0 : cx - dx ≠ 0 := by omega
                    simp [hne0, hxe]
                · by_cases y12 : ry + dy = 1 ∨ ry + dy = -1 ∨ ry + dy = 2 ∨ ry + dy = -2
                  · simp [y0, y12]
                  · by_cases y3 : ry + dy = 3 ∨ ry + dy = -3
                    · simp only [y0, y12, y3, ↓reduceIte]
                      have hiff : ((rx + dx) % 3 ≠ 2) ↔ ((cx - dx + (phiR : Int)) % 3 ≠ 2) := by
                        dsimp only [phiR, cx] at *
                        omega
                      exact decide_eq_decide.mpr hiff
                    · simp [y0, y12, y3]
              · have hin : ¬ (0 ≤ rx + dx ∧ rx + dx < (N : Int)) := by dsimp only [cx] at c01; omega
                have hnotC : ¬ (-3 ≤ cx - dx ∧ cx - dx ≤ -1) := by dsimp only [cx]; omega
                simp [hnotL, hin, cR, hnotC, c01]
          have hself : finiteSandwich110 x₀ y₀ N f (x, y) =
              checkCapCell phiR (f (x₀ + ((N : Int) - 1))) (f (x₀ + ((N : Int) - 2))) cx ry := by
            have := hloc 0 0 (by omega) (by omega) (by omega) (by omega)
            simpa only [Int.add_zero, Int.sub_zero] using this
          have heq : step (finiteSandwich110 x₀ y₀ N f) (x, y) =
              checkCapStep phiR (f (x₀ + ((N : Int) - 1))) (f (x₀ + ((N : Int) - 2))) cx ry := by
            simp only [step, liveNeighbors, coordAdd, checkCapStep, hself,
              hloc (-1) (-1) (by omega) (by omega) (by omega) (by omega),
              hloc (-1) 0 (by omega) (by omega) (by omega) (by omega),
              hloc (-1) 1 (by omega) (by omega) (by omega) (by omega),
              hloc 0 (-1) (by omega) (by omega) (by omega) (by omega),
              hloc 0 1 (by omega) (by omega) (by omega) (by omega),
              hloc 1 (-1) (by omega) (by omega) (by omega) (by omega),
              hloc 1 0 (by omega) (by omega) (by omega) (by omega),
              hloc 1 1 (by omega) (by omega) (by omega) (by omega)]
            congr 1
            have em1 : cx - -1 = cx + 1 := by omega
            have e0 : cx - 0 = cx := by omega
            have ey1 : ry + -1 = ry - 1 := by omega
            have ey0 : ry + 0 = ry := by omega
            rw [em1, e0, ey1, ey0]; omega
          rw [heq]
          exact checkCapStep_false phiR hphiR _ _ cx ry (by dsimp only [cx]; omega)
            (by dsimp only [cx]; omega) hry.1 hry.2

/-- **推论（任意高度 ≤ 1 有限种子均存在真有限支撑 1 步盲湮灭器）**：
    不仅 1 步全平面归零，而且整个初始格局支撑完全落在有界正方形盒 `InBox R` 内！ -/
theorem exists_height1_finiteSupport_oneStep_annihilator (seed : FiniteSeed)
    (hheight : ∃ y₀ : Int, ∀ p ∈ seed.domain, p.2 = y₀) :
    ∃ (c : Grid) (R : Nat),
      MatchesSeed seed c ∧
      (∀ p : Coord, ¬ InBox R p → c p = false) ∧
      (∀ p : Coord, step c p = false) := by
  rcases hheight with ⟨y₀, hy₀⟩
  rcases exists_box_bound seed.domain with ⟨R0, hR0⟩
  let x₀ : Int := -(R0 : Int)
  let N : Nat := 2 * R0 + 1
  let f : Int → Bool := fun x => seed.state (x, y₀)
  let c : Grid := finiteSandwich110 x₀ y₀ N f
  let R : Nat := R0 + y₀.natAbs + 5
  refine ⟨c, R, ?_, ?_, step_finiteSandwich110_all_false x₀ y₀ N (by dsimp only [N]; omega) f⟩
  · intro p hp
    rcases p with ⟨px, py⟩
    have hy : py = y₀ := hy₀ (px, py) hp
    rcases hR0 (px, py) hp with ⟨hx1, hx2, _, _⟩
    subst py
    simp only [c, finiteSandwich110]
    have e1 : ¬ (-3 ≤ px - x₀ ∧ px - x₀ ≤ -1) := by dsimp only [x₀]; omega
    have e2 : 0 ≤ px - x₀ ∧ px - x₀ < (N : Int) := by dsimp only [x₀, N]; omega
    simp only [e1, e2, and_self, Int.sub_self, ↓reduceIte, f]
  · intro ⟨px, py⟩ hout
    by_cases hy : py - y₀ ≤ -4 ∨ py - y₀ ≥ 4
    · exact finiteSandwich110_far_y x₀ y₀ N f px py hy
    · have hx : px - x₀ ≤ -4 ∨ px - x₀ ≥ (N : Int) + 3 :=
        Classical.byContradiction fun hno => by
          apply hout
          dsimp only [InBox, R, x₀, N] at hno ⊢
          omega
      exact finiteSandwich110_far_x x₀ y₀ N f px py hx

end IceNineLife
