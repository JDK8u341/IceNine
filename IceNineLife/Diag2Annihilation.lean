/-
  Diag2Annihilation.lean

  45° 对角线宽 ≤ 2（`d₀ ≤ x - y ≤ d₀ + 1`）与反对角线宽 ≤ 2（`u₀ ≤ x + y ≤ u₀ + 1`）的
  **1 步全平面盲湮灭三明治定理**（零占位、零自定义公理、纯内核验证）：

  对任意无限长 45° 双对角带 `d₀ ≤ x - y ≤ d₀ + 1` 上任意排布 `f`，定义周期 2、每侧厚 7 的
  数据无关外衬 `diag2Sandwich d₀ f`（记 `d := (x - y) - d₀`）：
    - `d ∈ {0, 1}`：嵌入任意格局 `f`；
    - `d ∈ {-1, -2, -4, 2, 3, 5}`：全 `true`；
    - `d ∈ {-3, -7, 4, 8}`：按横坐标奇偶交替 `x % 2 = 0`；
    - 其余全 `false`。

  核心几何机制：在 45° 对角坐标中，Moore 邻域跨度达到 `Δd ∈ {-2, -1, 0, +1, +2}`，
  使得 `d = 0` 的每个格点同时看到 `d = -1`（2 格）、`d = -2`（1 格）与 `d = +2`（1 格），
  外衬直接提供 ≥ 4 个活邻；对称地 `d = 1` 的每个格点看到 `d = -1`（1 格）、`d = +2`（2 格）与
  `d = +3`（1 格），外衬同样直接提供 ≥ 4 个活邻！因而无需任何自动机与输入依赖，
  **仅演化 1 步**整个无限平面 $\mathbb{Z}^2$ 即严格归零！

  由此立刻证得（涵盖任意横向/对角长度）：
    1. `step_diag2Sandwich_all_false`：1 步全平面盲湮灭；
    2. `no_diagMinus2_superstable_pattern`、`no_diagPlus2_superstable_pattern`：
       标准 B3/S23 不存在任何 45° 宽 ≤ 2 超稳定构型；
    3. `diagMinus2_reignitable`、`diagPlus2_reignitable`：
       所有 45° 宽 ≤ 2 构型均满足任意晚时刻原点可重燃性 `IsReignitable`（性质 R）；
    4. `no_diagMinus2_deadCore`、`no_diagPlus2_deadCore`：
       所有 45° 宽 ≤ 2 构型均不存在原点永久死核（¬D）。
-/

import IceNineLife.DeadCoreAndObliteration

namespace IceNineLife

/-- 关于 45° 双对角带 `d₀ ≤ x - y ≤ d₀ + 1` 的周期 2、1 步全平面盲湮灭三明治格局。 -/
def diag2Sandwich (d₀ : Int) (f : Grid) : Grid :=
  fun p =>
    let d := (p.1 - p.2) - d₀
    if d = 0 ∨ d = 1 then f p
    else if d = -1 ∨ d = -2 ∨ d = -4 ∨ d = 2 ∨ d = 3 ∨ d = 5 then true
    else if d = -3 ∨ d = -7 ∨ d = 4 ∨ d = 8 then decide (p.1 % 2 = 0)
    else false

theorem diag2Sandwich_on_strip (d₀ : Int) (f : Grid) (p : Coord)
    (hp : d₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₀ + 1) :
    diag2Sandwich d₀ f p = f p := by
  simp only [diag2Sandwich]
  have h01 : (p.1 - p.2) - d₀ = 0 ∨ (p.1 - p.2) - d₀ = 1 := by omega
  simp [h01]

private theorem boolToNat_true_d2 : boolToNat true = 1 := rfl
private theorem boolToNat_false_d2 : boolToNat false = 0 := rfl

private theorem mod2_even_adj_sum (x : Int) :
    boolToNat (decide (x % 2 = 0)) + boolToNat (decide ((x + 1) % 2 = 0)) = 1 ∧
    boolToNat (decide ((x + -1) % 2 = 0)) + boolToNat (decide (x % 2 = 0)) = 1 ∧
    boolToNat (decide ((x + -1) % 2 = 0)) = boolToNat (decide ((x + 1) % 2 = 0)) := by
  have hr0 : 0 ≤ x % 2 := Int.emod_nonneg x (by omega)
  have hr2 : x % 2 < 2 := Int.emod_lt_of_pos x (by omega)
  have hc : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hc with h | h
  · have hm : (x + -1) % 2 = 1 := by omega
    have hp : (x + 1) % 2 = 1 := by omega
    simp [h, hm, hp, boolToNat]
  · have hm : (x + -1) % 2 = 0 := by omega
    have hp : (x + 1) % 2 = 0 := by omega
    simp [h, hm, hp, boolToNat]

private theorem diag2_true (d₀ : Int) (f : Grid) (ax ay : Int)
    (h : (ax - ay) - d₀ = -1 ∨ (ax - ay) - d₀ = -2 ∨ (ax - ay) - d₀ = -4 ∨
         (ax - ay) - d₀ = 2 ∨ (ax - ay) - d₀ = 3 ∨ (ax - ay) - d₀ = 5) :
    diag2Sandwich d₀ f (ax, ay) = true := by
  simp only [diag2Sandwich]
  have h01 : ¬ ((ax - ay) - d₀ = 0 ∨ (ax - ay) - d₀ = 1) := by omega
  simp [h01, h]

private theorem diag2_even (d₀ : Int) (f : Grid) (ax ay : Int)
    (h : (ax - ay) - d₀ = -3 ∨ (ax - ay) - d₀ = -7 ∨
         (ax - ay) - d₀ = 4 ∨ (ax - ay) - d₀ = 8) :
    diag2Sandwich d₀ f (ax, ay) = decide (ax % 2 = 0) := by
  simp only [diag2Sandwich]
  have h01 : ¬ ((ax - ay) - d₀ = 0 ∨ (ax - ay) - d₀ = 1) := by omega
  have h1 : ¬ ((ax - ay) - d₀ = -1 ∨ (ax - ay) - d₀ = -2 ∨ (ax - ay) - d₀ = -4 ∨
               (ax - ay) - d₀ = 2 ∨ (ax - ay) - d₀ = 3 ∨ (ax - ay) - d₀ = 5) := by omega
  simp [h01, h1, h]

private theorem diag2_false (d₀ : Int) (f : Grid) (ax ay : Int)
    (h : (ax - ay) - d₀ = -5 ∨ (ax - ay) - d₀ = -6 ∨ (ax - ay) - d₀ = 6 ∨ (ax - ay) - d₀ = 7 ∨
         (ax - ay) - d₀ ≤ -8 ∨ (ax - ay) - d₀ ≥ 9) :
    diag2Sandwich d₀ f (ax, ay) = false := by
  simp only [diag2Sandwich]
  have h01 : ¬ ((ax - ay) - d₀ = 0 ∨ (ax - ay) - d₀ = 1) := by omega
  have h1 : ¬ ((ax - ay) - d₀ = -1 ∨ (ax - ay) - d₀ = -2 ∨ (ax - ay) - d₀ = -4 ∨
               (ax - ay) - d₀ = 2 ∨ (ax - ay) - d₀ = 3 ∨ (ax - ay) - d₀ = 5) := by omega
  have h2 : ¬ ((ax - ay) - d₀ = -3 ∨ (ax - ay) - d₀ = -7 ∨
               (ax - ay) - d₀ = 4 ∨ (ax - ay) - d₀ = 8) := by omega
  simp [h01, h1, h2]

private theorem lifeRule_ge4_d2 (b : Bool) (n : Nat) (hn : n ≥ 4) : lifeRule b n = false := by
  cases b <;> cases n with
  | zero => omega
  | succ n1 => cases n1 with
    | zero => omega
    | succ n2 => cases n2 with
      | zero => omega
      | succ n3 => cases n3 with
        | zero => omega
        | succ _ => rfl

private theorem lifeRule_le1_d2 (b : Bool) (n : Nat) (hn : n ≤ 1) : lifeRule b n = false := by
  cases b <;> cases n with
  | zero => rfl
  | succ n1 => cases n1 with
    | zero => rfl
    | succ _ => omega

private theorem lifeRule_dead_le2_d2 (n : Nat) (hn : n ≤ 2) : lifeRule false n = false := by
  cases n with
  | zero => rfl
  | succ n1 => cases n1 with
    | zero => rfl
    | succ n2 => cases n2 with
      | zero => rfl
      | succ _ => omega

/-- **核心定理（45° 宽 ≤ 2 的 1 步全平面盲湮灭定理）**：
    无论 `f` 在双对角带 `d₀ ≤ x - y ≤ d₀ + 1` 上取任何状态，`diag2Sandwich d₀ f` 经 `B3/S23`
    演化**仅 1 步**，整个无限平面 $\mathbb{Z}^2$ 的每个细胞全部变为 `false`！ -/
theorem step_diag2Sandwich_all_false (d₀ : Int) (f : Grid) (p : Coord) :
    step (diag2Sandwich d₀ f) p = false := by
  rcases p with ⟨x, y⟩
  let d : Int := (x - y) - d₀
  have hmod := mod2_even_adj_sum x
  have h01 : ∀ b : Bool, boolToNat b ≤ 1 := fun b => by cases b <;> decide
  by_cases hfar : d ≤ -10 ∨ d ≥ 11
  · exact step_uniform_neighborhood (diag2Sandwich d₀ f) (x, y) false (fun dx dy _ _ _ _ =>
      diag2_false d₀ f (x + dx) (y + dy) (by dsimp only [d] at hfar; omega))
  · have hcs :
        d = 0 ∨ d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 ∨ d = 4 ∨
        d = -4 ∨ d = 5 ∨ d = -5 ∨ d = 6 ∨ d = -6 ∨ d = 7 ∨ d = -7 ∨ d = 8 ∨
        d = -8 ∨ d = 9 ∨ d = -9 ∨ d = 10 := by omega
    rcases hcs with h | h | h | h | h | h | h | h | h | h |
                    h | h | h | h | h | h | h | h | h | h
    · -- d = 0: d=-1 (2 格: (-1,0),(0,1)), d=-2 (1 格: (-1,1)), d=2 (1 格: (1,-1)) => ≥ 4
      apply lifeRule_ge4_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + -1) (y + 0) (by omega), diag2_true d₀ f (x + 0) (y + 1) (by omega),
        diag2_true d₀ f (x + -1) (y + 1) (by omega), diag2_true d₀ f (x + 1) (y + -1) (by omega),
        boolToNat_true_d2]
      omega
    · -- d = 1: d=-1 (1 格: (-1,1)), d=2 (2 格: (0,-1),(1,0)), d=3 (1 格: (1,-1)) => ≥ 4
      apply lifeRule_ge4_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + -1) (y + 1) (by omega), diag2_true d₀ f (x + 0) (y + -1) (by omega),
        diag2_true d₀ f (x + 1) (y + 0) (by omega), diag2_true d₀ f (x + 1) (y + -1) (by omega),
        boolToNat_true_d2]
      omega
    · -- d = -1: d=-1 (2 格: (-1,-1),(1,1)), d=-2 (2 格: (-1,0),(0,1)) => ≥ 4
      apply lifeRule_ge4_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + -1) (y + -1) (by omega), diag2_true d₀ f (x + 1) (y + 1) (by omega),
        diag2_true d₀ f (x + -1) (y + 0) (by omega), diag2_true d₀ f (x + 0) (y + 1) (by omega),
        boolToNat_true_d2]
      omega
    · -- d = 2: d=2 (2 格: (-1,-1),(1,1)), d=3 (2 格: (0,-1),(1,0)) => ≥ 4
      apply lifeRule_ge4_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + -1) (y + -1) (by omega), diag2_true d₀ f (x + 1) (y + 1) (by omega),
        diag2_true d₀ f (x + 0) (y + -1) (by omega), diag2_true d₀ f (x + 1) (y + 0) (by omega),
        boolToNat_true_d2]
      omega
    · -- d = -2: d=-2 (2 格), d=-1 (2 格) => ≥ 4
      apply lifeRule_ge4_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + -1) (y + -1) (by omega), diag2_true d₀ f (x + 1) (y + 1) (by omega),
        diag2_true d₀ f (x + 0) (y + -1) (by omega), diag2_true d₀ f (x + 1) (y + 0) (by omega),
        boolToNat_true_d2]
      omega
    · -- d = 3: d=3 (2 格), d=2 (2 格) => ≥ 4
      apply lifeRule_ge4_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + -1) (y + -1) (by omega), diag2_true d₀ f (x + 1) (y + 1) (by omega),
        diag2_true d₀ f (x + -1) (y + 0) (by omega), diag2_true d₀ f (x + 0) (y + 1) (by omega),
        boolToNat_true_d2]
      omega
    · -- d = -3: d=-2 (2 格), d=-1 (1 格), d=-4 (2 格) => ≥ 5
      apply lifeRule_ge4_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + 0) (y + -1) (by omega), diag2_true d₀ f (x + 1) (y + 0) (by omega),
        diag2_true d₀ f (x + 1) (y + -1) (by omega), diag2_true d₀ f (x + -1) (y + 0) (by omega),
        diag2_true d₀ f (x + 0) (y + 1) (by omega), boolToNat_true_d2]
      omega
    · -- d = 4: d=3 (2 格), d=2 (1 格), d=5 (2 格) => ≥ 5
      apply lifeRule_ge4_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + -1) (y + 0) (by omega), diag2_true d₀ f (x + 0) (y + 1) (by omega),
        diag2_true d₀ f (x + -1) (y + 1) (by omega), diag2_true d₀ f (x + 0) (y + -1) (by omega),
        diag2_true d₀ f (x + 1) (y + 0) (by omega), boolToNat_true_d2]
      omega
    · -- d = -4: d=-4 (2 格), d=-2 (1 格), d=-3 (1 格，奇偶相邻) => ≥ 4
      apply lifeRule_ge4_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + -1) (y + -1) (by omega), diag2_true d₀ f (x + 1) (y + 1) (by omega),
        diag2_true d₀ f (x + 1) (y + -1) (by omega),
        diag2_even d₀ f (x + 0) (y + -1) (by omega), diag2_even d₀ f (x + 1) (y + 0) (by omega),
        boolToNat_true_d2]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = 5: d=5 (2 格), d=3 (1 格), d=4 (1 格，奇偶相邻) => ≥ 4
      apply lifeRule_ge4_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + -1) (y + -1) (by omega), diag2_true d₀ f (x + 1) (y + 1) (by omega),
        diag2_true d₀ f (x + -1) (y + 1) (by omega),
        diag2_even d₀ f (x + -1) (y + 0) (by omega), diag2_even d₀ f (x + 0) (y + 1) (by omega),
        boolToNat_true_d2]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = -5: 自身死；d=-4 贡献 2，d=-3 (x+1,y-1) 与 d=-7 (x-1,y+1) 同奇偶 => 2 或 4 (≠ 3)
      have hself : diag2Sandwich d₀ f (x, y) = false := diag2_false d₀ f x y (by omega)
      simp only [step, liveNeighbors, coordAdd, hself,
        diag2_true d₀ f (x + 0) (y + -1) (by omega), diag2_true d₀ f (x + 1) (y + 0) (by omega),
        diag2_even d₀ f (x + 1) (y + -1) (by omega), diag2_even d₀ f (x + -1) (y + 1) (by omega),
        diag2_false d₀ f (x + -1) (y + -1) (by omega), diag2_false d₀ f (x + -1) (y + 0) (by omega),
        diag2_false d₀ f (x + 0) (y + 1) (by omega), diag2_false d₀ f (x + 1) (y + 1) (by omega),
        boolToNat_true_d2, boolToNat_false_d2]
      rw [hmod.2.2]
      cases decide ((x + 1) % 2 = 0) <;> rfl
    · -- d = 6: 自身死；d=5 贡献 2，d=4 (x-1,y+1) 与 d=8 (x+1,y-1) 同奇偶 => 2 或 4 (≠ 3)
      have hself : diag2Sandwich d₀ f (x, y) = false := diag2_false d₀ f x y (by omega)
      simp only [step, liveNeighbors, coordAdd, hself,
        diag2_true d₀ f (x + -1) (y + 0) (by omega), diag2_true d₀ f (x + 0) (y + 1) (by omega),
        diag2_even d₀ f (x + -1) (y + 1) (by omega), diag2_even d₀ f (x + 1) (y + -1) (by omega),
        diag2_false d₀ f (x + -1) (y + -1) (by omega), diag2_false d₀ f (x + 0) (y + -1) (by omega),
        diag2_false d₀ f (x + 1) (y + 0) (by omega), diag2_false d₀ f (x + 1) (y + 1) (by omega),
        boolToNat_true_d2, boolToNat_false_d2]
      rw [hmod.2.2]
      cases decide ((x + 1) % 2 = 0) <;> rfl
    · -- d = -6: 自身死；d=-4 贡献 1，d=-7 贡献 1 => 2 活邻
      have hself : diag2Sandwich d₀ f (x, y) = false := diag2_false d₀ f x y (by omega)
      rw [step, hself]; apply lifeRule_dead_le2_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + 1) (y + -1) (by omega),
        diag2_even d₀ f (x + -1) (y + 0) (by omega), diag2_even d₀ f (x + 0) (y + 1) (by omega),
        diag2_false d₀ f (x + -1) (y + -1) (by omega), diag2_false d₀ f (x + 0) (y + -1) (by omega),
        diag2_false d₀ f (x + 1) (y + 0) (by omega), diag2_false d₀ f (x + -1) (y + 1) (by omega),
        diag2_false d₀ f (x + 1) (y + 1) (by omega), boolToNat_true_d2, boolToNat_false_d2]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = 7: 自身死；d=5 贡献 1，d=8 贡献 1 => 2 活邻
      have hself : diag2Sandwich d₀ f (x, y) = false := diag2_false d₀ f x y (by omega)
      rw [step, hself]; apply lifeRule_dead_le2_d2
      simp only [liveNeighbors, coordAdd,
        diag2_true d₀ f (x + -1) (y + 1) (by omega),
        diag2_even d₀ f (x + 0) (y + -1) (by omega), diag2_even d₀ f (x + 1) (y + 0) (by omega),
        diag2_false d₀ f (x + -1) (y + -1) (by omega), diag2_false d₀ f (x + -1) (y + 0) (by omega),
        diag2_false d₀ f (x + 0) (y + 1) (by omega), diag2_false d₀ f (x + 1) (y + -1) (by omega),
        diag2_false d₀ f (x + 1) (y + 1) (by omega), boolToNat_true_d2, boolToNat_false_d2]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = -7: 仅同对角线 (-1,-1),(1,1) 有可能活；x 偶时活邻 0，x 奇时自身死且活邻 2
      have hself : diag2Sandwich d₀ f (x, y) = decide (x % 2 = 0) := diag2_even d₀ f x y (by omega)
      simp only [step, liveNeighbors, coordAdd, hself,
        diag2_even d₀ f (x + -1) (y + -1) (by omega), diag2_even d₀ f (x + 1) (y + 1) (by omega),
        diag2_false d₀ f (x + -1) (y + 0) (by omega), diag2_false d₀ f (x + -1) (y + 1) (by omega),
        diag2_false d₀ f (x + 0) (y + -1) (by omega), diag2_false d₀ f (x + 0) (y + 1) (by omega),
        diag2_false d₀ f (x + 1) (y + -1) (by omega), diag2_false d₀ f (x + 1) (y + 0) (by omega),
        boolToNat_false_d2]
      have hr0 : 0 ≤ x % 2 := Int.emod_nonneg x (by omega)
      have hr2 : x % 2 < 2 := Int.emod_lt_of_pos x (by omega)
      have hc : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hc with h0 | h1
      · have hm : (x + -1) % 2 = 1 := by omega
        have hp : (x + 1) % 2 = 1 := by omega
        simp [h0, hm, hp, boolToNat, lifeRule]
      · have hm : (x + -1) % 2 = 0 := by omega
        have hp : (x + 1) % 2 = 0 := by omega
        simp [h1, hm, hp, boolToNat, lifeRule]
    · -- d = 8: 与 d = -7 完全对称
      have hself : diag2Sandwich d₀ f (x, y) = decide (x % 2 = 0) := diag2_even d₀ f x y (by omega)
      simp only [step, liveNeighbors, coordAdd, hself,
        diag2_even d₀ f (x + -1) (y + -1) (by omega), diag2_even d₀ f (x + 1) (y + 1) (by omega),
        diag2_false d₀ f (x + -1) (y + 0) (by omega), diag2_false d₀ f (x + -1) (y + 1) (by omega),
        diag2_false d₀ f (x + 0) (y + -1) (by omega), diag2_false d₀ f (x + 0) (y + 1) (by omega),
        diag2_false d₀ f (x + 1) (y + -1) (by omega), diag2_false d₀ f (x + 1) (y + 0) (by omega),
        boolToNat_false_d2]
      have hr0 : 0 ≤ x % 2 := Int.emod_nonneg x (by omega)
      have hr2 : x % 2 < 2 := Int.emod_lt_of_pos x (by omega)
      have hc : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hc with h0 | h1
      · have hm : (x + -1) % 2 = 1 := by omega
        have hp : (x + 1) % 2 = 1 := by omega
        simp [h0, hm, hp, boolToNat, lifeRule]
      · have hm : (x + -1) % 2 = 0 := by omega
        have hp : (x + 1) % 2 = 0 := by omega
        simp [h1, hm, hp, boolToNat, lifeRule]
    · -- d = -8: 仅 d=-7 贡献 1 活邻 => ≤ 1
      apply lifeRule_le1_d2
      simp only [liveNeighbors, coordAdd,
        diag2_even d₀ f (x + 0) (y + -1) (by omega), diag2_even d₀ f (x + 1) (y + 0) (by omega),
        diag2_false d₀ f (x + -1) (y + -1) (by omega), diag2_false d₀ f (x + -1) (y + 0) (by omega),
        diag2_false d₀ f (x + -1) (y + 1) (by omega), diag2_false d₀ f (x + 0) (y + 1) (by omega),
        diag2_false d₀ f (x + 1) (y + -1) (by omega), diag2_false d₀ f (x + 1) (y + 1) (by omega),
        boolToNat_false_d2]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = 9: 仅 d=8 贡献 1 活邻 => ≤ 1
      apply lifeRule_le1_d2
      simp only [liveNeighbors, coordAdd,
        diag2_even d₀ f (x + -1) (y + 0) (by omega), diag2_even d₀ f (x + 0) (y + 1) (by omega),
        diag2_false d₀ f (x + -1) (y + -1) (by omega), diag2_false d₀ f (x + -1) (y + 1) (by omega),
        diag2_false d₀ f (x + 0) (y + -1) (by omega), diag2_false d₀ f (x + 1) (y + -1) (by omega),
        diag2_false d₀ f (x + 1) (y + 0) (by omega), diag2_false d₀ f (x + 1) (y + 1) (by omega),
        boolToNat_false_d2]
      have hx0 : x + 0 = x := by omega
      rw [hx0]; omega
    · -- d = -9: 仅 d=-7 贡献至多 1 活邻 => ≤ 1
      apply lifeRule_le1_d2
      simp only [liveNeighbors, coordAdd,
        diag2_even d₀ f (x + 1) (y + -1) (by omega),
        diag2_false d₀ f (x + -1) (y + -1) (by omega), diag2_false d₀ f (x + -1) (y + 0) (by omega),
        diag2_false d₀ f (x + -1) (y + 1) (by omega), diag2_false d₀ f (x + 0) (y + -1) (by omega),
        diag2_false d₀ f (x + 0) (y + 1) (by omega), diag2_false d₀ f (x + 1) (y + 0) (by omega),
        diag2_false d₀ f (x + 1) (y + 1) (by omega), boolToNat_false_d2]
      have := h01 (decide ((x + 1) % 2 = 0)); omega
    · -- d = 10: 仅 d=8 贡献至多 1 活邻 => ≤ 1
      apply lifeRule_le1_d2
      simp only [liveNeighbors, coordAdd,
        diag2_even d₀ f (x + -1) (y + 1) (by omega),
        diag2_false d₀ f (x + -1) (y + -1) (by omega), diag2_false d₀ f (x + -1) (y + 0) (by omega),
        diag2_false d₀ f (x + 0) (y + -1) (by omega), diag2_false d₀ f (x + 0) (y + 1) (by omega),
        diag2_false d₀ f (x + 1) (y + -1) (by omega), diag2_false d₀ f (x + 1) (y + 0) (by omega),
        diag2_false d₀ f (x + 1) (y + 1) (by omega), boolToNat_false_d2]
      have := h01 (decide ((x + -1) % 2 = 0)); omega

theorem evolve_diag2Sandwich_all_false (d₀ : Int) (f : Grid) (t : Nat) (ht : t ≥ 1) (p : Coord) :
    evolve (diag2Sandwich d₀ f) t p = false := by
  have hsplit : t = 1 + (t - 1) := by omega
  rw [hsplit, evolve_add]
  have h1 : evolve (diag2Sandwich d₀ f) 1 = fun _ => false :=
    funext (step_diag2Sandwich_all_false d₀ f)
  rw [h1]
  exact evolve_empty (t - 1) p

/-- **定理（45° 主对角线宽 ≤ 2 无超稳定构型）**：
    标准 B3/S23 中不存在任何落在 `d₀ ≤ x - y ≤ d₀ + 1`（长度任意大！）的广义超稳定构型！ -/
theorem no_diagMinus2_superstable_pattern (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, d₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₀ + 1) :
    ¬ IsSuperstablePattern seed := by
  intro hss
  rcases hdiag with ⟨d₀, hd₀⟩
  let c : Grid := diag2Sandwich d₀ seed.state
  have hc : MatchesSeed seed c := fun p hp => diag2Sandwich_on_strip d₀ seed.state p (hd₀ p hp)
  rcases hss c hc with ⟨p, hp⟩
  rcases hp 1 with ⟨t, ht, hlive⟩
  rw [evolve_diag2Sandwich_all_false d₀ seed.state t ht p] at hlive
  cases hlive

/-- **定理（45° 反对角线宽 ≤ 2 无超稳定构型）**。 -/
theorem no_diagPlus2_superstable_pattern (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, u₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u₀ + 1) :
    ¬ IsSuperstablePattern seed := by
  intro hss
  rcases hanti with ⟨u₀, hu₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot270.apply
      state  := fun q => seed.state (D4.rot90.apply q) }
  have hrot : ∃ d₀ : Int, ∀ q ∈ rotSeed.domain, d₀ ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ d₀ + 1 := by
    refine ⟨u₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨px, py⟩
    have := hu₀ (px, py) hp
    dsimp only [D4.apply]; omega
  apply no_diagMinus2_superstable_pattern rotSeed hrot
  intro c hc
  let c' : Grid := fun p => c (D4.rot270.apply p)
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hmem : D4.rot270.apply p ∈ rotSeed.domain := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := hc (D4.rot270.apply p) hmem
    dsimp only [rotSeed] at h
    have hinv : D4.rot90.apply (D4.rot270.apply p) = p := D4.apply_inv_left D4.rot270 p
    rw [hinv] at h
    exact h
  rcases hss c' hc' with ⟨p, hp⟩
  refine ⟨D4.rot270.apply p, fun T => ?_⟩
  rcases hp T with ⟨t, ht, hlive⟩
  rw [evolve_d4_equivariant D4.rot270 c t p] at hlive
  exact ⟨t, ht, hlive⟩

/-- **定理（45° 主对角线宽 ≤ 2 全可重燃定理：性质 R 成立）**。 -/
theorem diagMinus2_reignitable (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, d₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₀ + 1) :
    IsReignitable seed := by
  rcases hdiag with ⟨d₀, hd₀⟩
  intro T
  let K : Nat := d₀.natAbs + T + 25
  let sw : Grid := diag2Sandwich d₀ seed.state
  let gl : Grid := gliderGrid (-(K : Int), (K : Int))
  let c : Grid := overlayGrid sw gl
  have hsw_zero : ∀ p : Coord, (p.1 - p.2) - d₀ ≤ -8 → sw p = false := fun p hp =>
    diag2_false d₀ seed.state p.1 p.2 (by omega)
  have hgl_zero : ∀ p : Coord, (p.1 - p.2) - d₀ ≥ -12 → gl p = false := by
    intro p hp
    cases hv : gl p with
    | false => rfl
    | true =>
      exfalso
      have hb := gliderGrid_support_bound (-(K : Int), (K : Int)) 0 p hv
      dsimp only [K] at hb; omega
  have hc : MatchesSeed seed c := by
    intro p hp
    have hd := hd₀ p hp
    have hgl0 : gl p = false := hgl_zero p (by omega)
    simp only [c, overlayGrid, hgl0, Bool.or_false]
    exact diag2Sandwich_on_strip d₀ seed.state p hd
  have hstep1 : step c = step gl := by
    funext p
    by_cases hp : (p.1 - p.2) - d₀ ≥ -10
    · have hloc : ∀ δ : Coord, InBox 1 δ → c (coordAdd p δ) = sw (coordAdd p δ) := by
        intro δ hδ
        rcases hδ with ⟨a, b, c1, d⟩
        have hz := hgl_zero (coordAdd p δ) (by dsimp only [coordAdd]; omega)
        simp only [c, overlayGrid, hz, Bool.or_false]
      rw [step_local_agree hloc, step_diag2Sandwich_all_false]
      symm
      exact step_uniform_neighborhood gl p false (fun dx dy hx1 hx2 hy1 hy2 =>
        hgl_zero (coordAdd p (dx, dy)) (by dsimp only [coordAdd]; omega))
    · have hloc : ∀ δ : Coord, InBox 1 δ → c (coordAdd p δ) = gl (coordAdd p δ) := by
        intro δ hδ
        rcases hδ with ⟨a, b, c1, d⟩
        have hz := hsw_zero (coordAdd p δ) (by dsimp only [coordAdd]; omega)
        simp only [c, overlayGrid, hz, Bool.false_or]
      rw [step_local_agree hloc]
  refine ⟨c, hc, 4 * K, by dsimp only [K]; omega, ?_⟩
  have hsplit : 4 * K = 1 + (4 * K - 1) := by dsimp only [K]; omega
  rw [hsplit, evolve_add]
  have he1 : evolve c 1 = evolve gl 1 := hstep1
  rw [he1, ← evolve_add, ← hsplit]
  exact glider_hits_origin K

/-- **定理（45° 反对角线宽 ≤ 2 全可重燃定理）**。 -/
theorem diagPlus2_reignitable (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, u₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u₀ + 1) :
    IsReignitable seed := by
  rcases hanti with ⟨u₀, hu₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot270.apply
      state  := fun q => seed.state (D4.rot90.apply q) }
  have hrot : ∃ d₀ : Int, ∀ q ∈ rotSeed.domain, d₀ ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ d₀ + 1 := by
    refine ⟨u₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨px, py⟩
    have := hu₀ (px, py) hp
    dsimp only [D4.apply]; omega
  intro T
  rcases diagMinus2_reignitable rotSeed hrot T with ⟨c, hc, t, ht, hlive⟩
  let c' : Grid := fun p => c (D4.rot270.apply p)
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hmem : D4.rot270.apply p ∈ rotSeed.domain := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := hc (D4.rot270.apply p) hmem
    dsimp only [rotSeed] at h
    have hinv : D4.rot90.apply (D4.rot270.apply p) = p := D4.apply_inv_left D4.rot270 p
    rw [hinv] at h
    exact h
  refine ⟨c', hc', t, ht, ?_⟩
  rw [evolve_d4_equivariant D4.rot270 c t (0, 0)]
  exact hlive

/-- 推论：45° 主/反对角线宽 ≤ 2 均不存在原点永久死核（¬D）。 -/
theorem no_diagMinus2_deadCore (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, d₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₀ + 1) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  (isReignitable_iff_not_deadCore seed).mp (diagMinus2_reignitable seed hdiag)

theorem no_diagPlus2_deadCore (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, u₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u₀ + 1) :
    ¬ ∃ T : Nat, IsUniformDeadCore seed T 0 :=
  (isReignitable_iff_not_deadCore seed).mp (diagPlus2_reignitable seed hanti)

end IceNineLife
