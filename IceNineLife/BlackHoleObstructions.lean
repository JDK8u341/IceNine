/-
  IceNineLife/BlackHoleObstructions.lean

  标准康威生命游戏（B3/S23）中对抗性黑洞模式的结构障碍与部分不存在性定理：
  1. 光锥局部性（`evolve_local_agree`）：光速上限 c = 1；
  2. 有限支撑永不灭绝定理（`blackHole_finiteSupport_never_dies`）：
     任何黑洞模式的任意有限支撑扩张都绝对不可能在有限步内全灭；
  3. 6×6 稠密空间覆盖定理（`blackHole_visits_every_6x6`）：
     任何黑洞模式在任意有限支撑扩张下，其历史活细胞必须访问 ℤ² 上的每一个 6×6 方框；
  4. 镜像沟槽永久死线定理（`mirrorGutter_forever_dead`）：
     关于偶对称轴全零的直线永久保持全死，且黑洞模式在任意有限环面上必有限步全灭；
  5. 高度 ≤ 3 / 宽度 ≤ 3 无黑洞模式定理（`no_height3_blackHole_pattern` / `no_width3_blackHole_pattern`）：
     利用垂直周期 3 + Neumann 镜像的 15 态 `2×2` 方块防火墙，严格证伪一切任意长度的 N×3 与 3×N 黑洞模式；
  6. Baire 纲一致永久死核归约定理（`blackHole_has_uniform_dead_core`）：
     在纯 Lean 4 核心的康托空间上证明任何黑洞模式必存在一致永久死核扩张；
  7. 三值 Kleene 逻辑 c/2 必然侵蚀定理（`kleene3_erosion_half_c`）。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Tiling
import IceNineLife.Density
import IceNineLife.BlackHoleSuperstable

namespace IceNineLife

/-! ### 第一部分：光锥局部性、有限支撑永不灭绝与 6×6 空间覆盖定理 -/

/-- 单步光锥局部性：若两个格局在 `p` 的 3×3 邻域上一致，则它们在 `p` 处的下一步状态相同。 -/
theorem step_local_agree {g₁ g₂ : Grid} {p : Coord}
    (h : ∀ δ : Coord, InBox 1 δ → g₁ (coordAdd p δ) = g₂ (coordAdd p δ)) :
    step g₁ p = step g₂ p := by
  have h0 : g₁ p = g₂ p := by
    have := h (0, 0) ⟨by omega, by omega, by omega, by omega⟩
    rwa [coordAdd_zero] at this
  have hnn := h (-1, -1) ⟨by omega, by omega, by omega, by omega⟩
  have hn0 := h (-1, 0)  ⟨by omega, by omega, by omega, by omega⟩
  have hnp := h (-1, 1)  ⟨by omega, by omega, by omega, by omega⟩
  have h0n := h (0, -1)  ⟨by omega, by omega, by omega, by omega⟩
  have h0p := h (0, 1)   ⟨by omega, by omega, by omega, by omega⟩
  have hpn := h (1, -1)  ⟨by omega, by omega, by omega, by omega⟩
  have hp0 := h (1, 0)   ⟨by omega, by omega, by omega, by omega⟩
  have hpp := h (1, 1)   ⟨by omega, by omega, by omega, by omega⟩
  simp only [step, liveNeighbors, h0, hnn, hn0, hnp, h0n, h0p, hpn, hp0, hpp]

/-- 有限光速定理（c = 1）：若两格局在 `p + [-t, t]²` 上完全一致，则第 `t` 代在 `p` 处状态相同。 -/
theorem evolve_local_agree {g₁ g₂ : Grid} (t : Nat) :
    ∀ p : Coord,
      (∀ δ : Coord, InBox t δ → g₁ (coordAdd p δ) = g₂ (coordAdd p δ)) →
      evolve g₁ t p = evolve g₂ t p := by
  induction t with
  | zero =>
    intro p h
    have := h (0, 0) ⟨by omega, by omega, by omega, by omega⟩
    simpa [evolve, coordAdd_zero] using this
  | succ k ih =>
    intro p h
    change step (evolve g₁ k) p = step (evolve g₂ k) p
    apply step_local_agree
    intro δ₁ hδ₁
    apply ih (coordAdd p δ₁)
    intro δ₂ hδ₂
    have heq : coordAdd (coordAdd p δ₁) δ₂ = coordAdd p (coordAdd δ₁ δ₂) := coordAdd_assoc p δ₁ δ₂
    rw [heq]
    apply h (coordAdd δ₁ δ₂)
    rcases hδ₁ with ⟨a1, b1, c1, d1⟩
    rcases hδ₂ with ⟨a2, b2, c2, d2⟩
    simp only [InBox, coordAdd]
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- 以 `q` 为左下角的孤立 `2×2` 方块格局（B3/S23 经典静物）。 -/
def blockGrid (q : Coord) : Grid :=
  fun p => decide ((p.1 == q.1 || p.1 == q.1 + 1) && (p.2 == q.2 || p.2 == q.2 + 1))

private theorem blockGrid_rel (qx qy dx dy : Int) :
    blockGrid (qx, qy) (qx + dx, qy + dy) =
      decide ((dx == 0 || dx == 1) && (dy == 0 || dy == 1)) := by
  unfold blockGrid
  congr 1
  have h1 : (qx + dx == qx) = (dx == 0) := by
    cases h : (qx + dx == qx) <;> cases h' : (dx == 0) <;>
      simp_all only [beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  have h2 : (qx + dx == qx + 1) = (dx == 1) := by
    cases h : (qx + dx == qx + 1) <;> cases h' : (dx == 1) <;>
      simp_all only [beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  have h3 : (qy + dy == qy) = (dy == 0) := by
    cases h : (qy + dy == qy) <;> cases h' : (dy == 0) <;>
      simp_all only [beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  have h4 : (qy + dy == qy + 1) = (dy == 1) := by
    cases h : (qy + dy == qy + 1) <;> cases h' : (dy == 1) <;>
      simp_all only [beq_iff_eq, beq_eq_false_iff_ne] <;> omega
  simp only [h1, h2, h3, h4]

/-- 孤立 `2×2` 方块是 B3/S23 下的严格静物（每步演化的不动点）。 -/
theorem step_blockGrid (q p : Coord) : step (blockGrid q) p = blockGrid q p := by
  rcases q with ⟨qx, qy⟩
  rcases p with ⟨px, py⟩
  by_cases hfar : px < qx - 1 ∨ px > qx + 2 ∨ py < qy - 1 ∨ py > qy + 2
  · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        blockGrid (qx, qy) (coordAdd (px, py) (dx, dy)) = false := by
      intro dx dy hx1 hx2 hy1 hy2
      simp only [blockGrid, coordAdd, decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq]
      omega
    have hstep := step_uniform_neighborhood (blockGrid (qx, qy)) (px, py) false hzero
    have hcur := hzero 0 0 (by omega) (by omega) (by omega) (by omega)
    rw [coordAdd_zero] at hcur
    rw [hstep, hcur]
  · let dx : Int := px - qx
    let dy : Int := py - qy
    have hp_eq : (px, py) = (qx + dx, qy + dy) := by
      apply Prod.ext <;> dsimp only [dx, dy] <;> omega
    rw [hp_eq]
    have hstep_rel : ∀ a b : Int,
        blockGrid (qx, qy) (coordAdd (qx + dx, qy + dy) (a, b)) =
          decide (((dx + a) == 0 || (dx + a) == 1) && ((dy + b) == 0 || (dy + b) == 1)) := by
      intro a b
      have heq : coordAdd (qx + dx, qy + dy) (a, b) = (qx + (dx + a), qy + (dy + b)) := by
        apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [heq, blockGrid_rel]
    simp only [step, liveNeighbors, hstep_rel, blockGrid_rel]
    have hdx : dx = -1 ∨ dx = 0 ∨ dx = 1 ∨ dx = 2 := by omega
    have hdy : dy = -1 ∨ dy = 0 ∨ dy = 1 ∨ dy = 2 := by omega
    rcases hdx with h | h | h | h <;> rcases hdy with k | k | k | k <;> rw [h, k] <;> rfl

theorem evolve_blockGrid (q : Coord) (t : Nat) :
    ∀ p : Coord, evolve (blockGrid q) t p = blockGrid q p := by
  induction t with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    change step (evolve (blockGrid q) k) p = blockGrid q p
    rw [step_congr ih p]
    exact step_blockGrid q p

/-- 格局 `g` 具有有限支撑（全部活细胞落在某个闭方框 `[-M, M]²` 内）。 -/
def HasFiniteSupport (g : Grid) : Prop :=
  ∃ M : Nat, ∀ p : Coord, ¬ InBox M p → g p = false

/-- 叠加格局：两个格局逐点取逻辑或。 -/
def overlayGrid (g₁ g₂ : Grid) : Grid :=
  fun p => g₁ p || g₂ p

/-- 局部无扰动定理：若格局 `c` 的所有演化代在 `q` 的 `6×6` 保护区 `q + [-2, 3]²` 内始终全死，
    则将 `blockGrid q` 叠加到 `c` 上后，两者在所有时刻互不干扰：`evolve (c ∨ block q) t = evolve c t ∨ block q`。 -/
theorem evolve_overlay_block_disjoint {c : Grid} {q : Coord}
    (havoid : ∀ t : Nat, ∀ dx dy : Int, -2 ≤ dx → dx ≤ 3 → -2 ≤ dy → dy ≤ 3 →
      evolve c t (coordAdd q (dx, dy)) = false) :
    ∀ t : Nat, ∀ p : Coord,
      evolve (overlayGrid c (blockGrid q)) t p = overlayGrid (evolve c t) (blockGrid q) p := by
  intro t
  induction t with
  | zero =>
    intro p; rfl
  | succ k ih =>
    intro p
    change step (evolve (overlayGrid c (blockGrid q)) k) p =
      overlayGrid (step (evolve c k)) (blockGrid q) p
    rw [step_congr ih p]
    rcases q with ⟨qx, qy⟩
    rcases p with ⟨px, py⟩
    by_cases hin : qx - 1 ≤ px ∧ px ≤ qx + 2 ∧ qy - 1 ≤ py ∧ py ≤ qy + 2
    · have hloc : ∀ δ : Coord, InBox 1 δ →
          overlayGrid (evolve c k) (blockGrid (qx, qy)) (coordAdd (px, py) δ) =
            blockGrid (qx, qy) (coordAdd (px, py) δ) := by
        intro δ hδ
        rcases hδ with ⟨a, b, c1, d⟩
        have hc0 : evolve c k (coordAdd (px, py) δ) = false := by
          have := havoid k (px + δ.1 - qx) (py + δ.2 - qy) (by omega) (by omega) (by omega) (by omega)
          have heq : coordAdd (qx, qy) (px + δ.1 - qx, py + δ.2 - qy) = coordAdd (px, py) δ := by
            apply Prod.ext <;> dsimp only [coordAdd] <;> omega
          rwa [heq] at this
        simp only [overlayGrid, hc0, Bool.false_or]
      rw [step_local_agree hloc, step_blockGrid]
      have hcp : step (evolve c k) (px, py) = false := by
        have := havoid (k + 1) (px - qx) (py - qy) (by omega) (by omega) (by omega) (by omega)
        have heq : coordAdd (qx, qy) (px - qx, py - qy) = (px, py) := by
          apply Prod.ext <;> dsimp only [coordAdd] <;> omega
        rwa [heq] at this
      simp only [overlayGrid, hcp, Bool.false_or]
    · have hloc : ∀ δ : Coord, InBox 1 δ →
          overlayGrid (evolve c k) (blockGrid (qx, qy)) (coordAdd (px, py) δ) =
            evolve c k (coordAdd (px, py) δ) := by
        intro δ hδ
        rcases hδ with ⟨a, b, c1, d⟩
        have hb0 : blockGrid (qx, qy) (coordAdd (px, py) δ) = false := by
          simp only [blockGrid, coordAdd, decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true,
            beq_iff_eq]
          omega
        simp only [overlayGrid, hb0, Bool.or_false]
      rw [step_local_agree hloc]
      have hbp : blockGrid (qx, qy) (px, py) = false := by
        simp only [blockGrid, decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        omega
      simp only [overlayGrid, hbp, Bool.or_false]

/-- 空格局经过任意步仍为空格局。 -/
theorem evolve_empty (t : Nat) : ∀ p : Coord, evolve (fun _ => false) t p = false := by
  induction t with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    change step (evolve (fun _ => false) k) p = false
    exact step_uniform_neighborhood (evolve (fun _ => false) k) p false
      (fun dx dy _ _ _ _ => ih (coordAdd p (dx, dy)))

/-- 有限支撑格局 `c` 的 `t` 代演化支撑半径不超过 `M + t`。 -/
theorem evolve_finiteSupport_bound {c : Grid} {M : Nat}
    (hsupp : ∀ p : Coord, ¬ InBox M p → c p = false) (t : Nat) :
    ∀ p : Coord, ¬ InBox (M + t) p → evolve c t p = false := by
  intro p hout
  have hloc : ∀ δ : Coord, InBox t δ → c (coordAdd p δ) = (fun _ => false) (coordAdd p δ) := by
    intro δ hδ
    apply hsupp
    intro hin
    apply hout
    rcases hδ with ⟨a1, b1, c1, d1⟩
    rcases hin with ⟨a2, b2, c2, d2⟩
    simp only [coordAdd] at a2 b2 c2 d2
    simp only [InBox]
    refine ⟨by omega, by omega, by omega, by omega⟩
  rw [evolve_local_agree (g₂ := fun _ => false) t p hloc, evolve_empty]

/-- 演化时间加法性：`evolve c (t₁ + t₂) p = evolve (evolve c t₁) t₂ p`。 -/
theorem evolve_add (c : Grid) (t₁ t₂ : Nat) :
    ∀ p : Coord, evolve c (t₁ + t₂) p = evolve (evolve c t₁) t₂ p := by
  induction t₂ with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    change step (evolve c (t₁ + k)) p = step (evolve (evolve c t₁) k) p
    exact step_congr ih p

/-- **定理 1（有限支撑永不灭绝二分定理）**：
    若 `seed` 是标准 `B3/S23` 中的对抗性黑洞模式，则**不存在**任何匹配 `seed` 的有限支撑格局 `c`
    能在有限步 `T` 内彻底清零为全死态！（由此可立即证伪任何拥有有限清零外部构型的种子。） -/
theorem blackHole_finiteSupport_never_dies {seed : FiniteSeed}
    (hbh : IsBlackHolePattern seed) (c : Grid) (hc : MatchesSeed seed c)
    (hfin : HasFiniteSupport c) :
    ¬ ∃ T : Nat, ∀ p : Coord, evolve c T p = false := by
  rintro ⟨T, hdeadT⟩
  rcases exists_box_bound seed.domain with ⟨R, hR⟩
  rcases hfin with ⟨M, hM⟩
  let q : Coord := (((R + M + T + 4 : Nat) : Int), 0)
  let c' : Grid := overlayGrid c (blockGrid q)
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hinR := hR p hp
    have hbp : blockGrid q p = false := by
      rcases hinR with ⟨a, b, c1, d⟩
      simp only [blockGrid, q, decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      omega
    simp only [c', overlayGrid, hbp, Bool.or_false]
    exact hc p hp
  have havoid : ∀ t : Nat, ∀ dx dy : Int, -2 ≤ dx → dx ≤ 3 → -2 ≤ dy → dy ≤ 3 →
      evolve c t (coordAdd q (dx, dy)) = false := by
    intro t dx dy hx1 hx2 hy1 hy2
    by_cases ht : t < T
    · apply evolve_finiteSupport_bound hM t
      intro hin
      rcases hin with ⟨a, b, _, _⟩
      simp only [coordAdd, q] at b
      omega
    · have hsum : T + (t - T) = t := by omega
      rw [← hsum, evolve_add]
      have hstep0 : ∀ k u, evolve (evolve c T) k u = false := by
        intro k
        induction k with
        | zero => intro u; exact hdeadT u
        | succ m ihm =>
          intro u
          change step (evolve (evolve c T) m) u = false
          exact step_uniform_neighborhood _ u false (fun a b _ _ _ _ => ihm (coordAdd u (a, b)))
      exact hstep0 (t - T) (coordAdd q (dx, dy))
  rcases hbh c' hc' q with ⟨S, hS⟩
  have hfalse : evolve c' S q = false := hS S (Nat.le_refl S)
  have htrue : evolve c' S q = true := by
    rw [evolve_overlay_block_disjoint havoid S q]
    have hbq : blockGrid q q = true := by simp [blockGrid]
    simp [overlayGrid, hbq]
  rw [hfalse] at htrue
  cases htrue

/-- **定理 2（6×6 稠密空间覆盖定理）**：
    对黑洞模式 `seed` 的任意扩张 `c`，以及远离种子的任意 6×6 方框 `q + [-2, 3]²`
    （只要 `q + [0, 1]²` 不与 `seed.domain` 相交），`evolve c` 的历史活细胞必然在某个时刻访问该 6×6 方框！ -/
theorem blackHole_visits_every_6x6 {seed : FiniteSeed}
    (hbh : IsBlackHolePattern seed) (c : Grid) (hc : MatchesSeed seed c)
    (q : Coord) (hdisj : ∀ p ∈ seed.domain, blockGrid q p = false) :
    ∃ t : Nat, ∃ dx dy : Int, -2 ≤ dx ∧ dx ≤ 3 ∧ -2 ≤ dy ∧ dy ≤ 3 ∧
      evolve c t (coordAdd q (dx, dy)) = true := by
  exact Classical.byContradiction fun hno => by
    have havoid : ∀ t : Nat, ∀ dx dy : Int, -2 ≤ dx → dx ≤ 3 → -2 ≤ dy → dy ≤ 3 →
        evolve c t (coordAdd q (dx, dy)) = false := by
      intro t dx dy hx1 hx2 hy1 hy2
      cases hval : evolve c t (coordAdd q (dx, dy))
      · rfl
      · exfalso
        exact hno ⟨t, dx, dy, hx1, hx2, hy1, hy2, hval⟩
    let c' : Grid := overlayGrid c (blockGrid q)
    have hc' : MatchesSeed seed c' := by
      intro p hp
      simp only [c', overlayGrid, hdisj p hp, Bool.or_false]
      exact hc p hp
    rcases hbh c' hc' q with ⟨S, hS⟩
    have hfalse : evolve c' S q = false := hS S (Nat.le_refl S)
    have htrue : evolve c' S q = true := by
      rw [evolve_overlay_block_disjoint havoid S q]
      have hbq : blockGrid q q = true := by simp [blockGrid]
      simp [overlayGrid, hbq]
    rw [hfalse] at htrue
    cases htrue

/-! ### 第二部分：镜像沟槽永久死线定理与环面有限步全灭定理 -/

/-- 关于垂直镜面 `x = a` 的偶对称性：`g (2a - x, y) = g (x, y)`。 -/
def IsVerticalMirror (a : Int) (g : Grid) : Prop :=
  ∀ x y : Int, g (2 * a - x, y) = g (x, y)

private theorem vmir_shift {a : Int} {g : Grid} (hsym : IsVerticalMirror a g)
    (x y dx dy : Int) :
    g (2 * a - x + dx, y + dy) = g (x - dx, y + dy) := by
  have heq : (2 * a - x + dx, y + dy) = (2 * a - (x - dx), y + dy) := by
    apply Prod.ext <;> omega
  rw [heq]
  exact hsym (x - dx) (y + dy)

/-- `step` 保持垂直偶对称性。 -/
theorem step_preserves_verticalMirror {a : Int} {g : Grid}
    (hsym : IsVerticalMirror a g) :
    IsVerticalMirror a (step g) := by
  intro x y
  simp only [step, liveNeighbors, coordAdd]
  rw [hsym x y,
    vmir_shift hsym x y (-1) (-1), vmir_shift hsym x y (-1) 0, vmir_shift hsym x y (-1) 1,
    vmir_shift hsym x y 0 (-1),    vmir_shift hsym x y 0 1,
    vmir_shift hsym x y 1 (-1),    vmir_shift hsym x y 1 0,    vmir_shift hsym x y 1 1]
  have e1 : x - -1 = x + 1 := by omega
  have e2 : x - 0  = x + 0 := by omega
  have e3 : x - 1  = x + -1 := by omega
  rw [e1, e2, e3]
  congr 1
  omega

/-- **定理 3（镜像沟槽永久死线定理）**：
    若初始格局关于直线 `x = a` 偶对称，且直线 `x = a` 上全为死细胞 `false`，
    则直线 `x = a` 在所有演化代 `t : Nat` 中永久保持全死（左右两半平面永不耦合）！ -/
theorem mirrorGutter_forever_dead {a : Int} {g : Grid}
    (hsym : IsVerticalMirror a g) (hdead : ∀ y : Int, g (a, y) = false) :
    ∀ t : Nat, IsVerticalMirror a (evolve g t) ∧ ∀ y : Int, evolve g t (a, y) = false := by
  intro t
  induction t with
  | zero =>
    exact ⟨hsym, hdead⟩
  | succ k ih =>
    rcases ih with ⟨hsymk, hdeadk⟩
    refine ⟨step_preserves_verticalMirror hsymk, ?_⟩
    intro y
    change step (evolve g k) (a, y) = false
    simp only [step, liveNeighbors, coordAdd]
    have h0 : evolve g k (a, y) = false := hdeadk y
    have h4 : evolve g k (a + 0, y + -1) = false := by simpa using hdeadk (y + -1)
    have h5 : evolve g k (a + 0, y + 1) = false := by simpa using hdeadk (y + 1)
    have sym_l : ∀ dy : Int, evolve g k (a + -1, y + dy) = evolve g k (a + 1, y + dy) := by
      intro dy
      have heq : (a + -1, y + dy) = (2 * a - (a + 1), y + dy) := by apply Prod.ext <;> omega
      rw [heq]
      exact hsymk (a + 1) (y + dy)
    rw [h0, sym_l (-1), sym_l 0, sym_l 1, h4, h5]
    have heven : (boolToNat (evolve g k (a + 1, y + -1)) +
        boolToNat (evolve g k (a + 1, y + 0)) +
        boolToNat (evolve g k (a + 1, y + 1)) +
        boolToNat false + boolToNat false +
        boolToNat (evolve g k (a + 1, y + -1)) +
        boolToNat (evolve g k (a + 1, y + 0)) +
        boolToNat (evolve g k (a + 1, y + 1))) ≠ 3 := by
      simp only [boolToNat]
      omega
    simp only [lifeRule, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne]
    exact heven

/-- 辅助引理：有限列表上一致最终死亡。 -/
private theorem eventually_dead_on_list_obs {A : Trajectory}
    (hdead : EventuallyDeadEverywhere A) (W : List Coord) :
    ∃ T : Nat, ∀ t ≥ T, ∀ w ∈ W, A t w = false := by
  induction W with
  | nil => exact ⟨0, fun _ _ _ hw => by cases hw⟩
  | cons u us ih =>
    rcases hdead u with ⟨Tu, hTu⟩
    rcases ih with ⟨Tus, hTus⟩
    refine ⟨Tu + Tus, fun t ht w hw => ?_⟩
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hmem
    · exact hTu t (by omega)
    · exact hTus t (by omega) w hmem

/-- **定理 4（有限环面全局有限步灭绝定理）**：
    与定理 1（有限支撑永不灭绝）形成鲜明对比：若 `seed` 是黑洞模式，则对任意 `M ≥ 2R + 1`，
    其在 `M × M` 环面上的周期平铺演化 `tiledGrid` 必然在某个统一有限步 `T` 后全盘灭绝！ -/
theorem blackHole_torus_dies_in_finite_time {seed : FiniteSeed}
    (hbh : IsBlackHolePattern seed) (R M : Nat)
    (hbound : ∀ p ∈ seed.domain, InBox R p) (hM : 2 * R + 1 ≤ M) :
    ∃ T : Nat, ∀ p : Coord, evolve (tiledGrid seed.state R M) T p = false := by
  have hc := tiledGrid_matches_seed seed R M hbound hM
  have hdead := hbh (tiledGrid seed.state R M) hc
  rcases eventually_dead_on_list_obs hdead (boxCoords M) with ⟨T, hT⟩
  refine ⟨T, ?_⟩
  intro p
  have hperX : IsSpatiallyPeriodic ((M : Int), 0) (evolve (tiledGrid seed.state R M) T) :=
    evolve_preserves_period (tiledGrid_periodic_x seed.state R M) T
  have hperY : IsSpatiallyPeriodic (0, (M : Int)) (evolve (tiledGrid seed.state R M) T) :=
    evolve_preserves_period (tiledGrid_periodic_y seed.state R M) T
  rcases p with ⟨px, py⟩
  let rx : Int := px % (M : Int)
  let ry : Int := py % (M : Int)
  have hrx0 : 0 ≤ rx := Int.emod_nonneg _ (by omega)
  have hrxM : rx < (M : Int) := Int.emod_lt_of_pos _ (by omega)
  have hry0 : 0 ≤ ry := Int.emod_nonneg _ (by omega)
  have hryM : ry < (M : Int) := Int.emod_lt_of_pos _ (by omega)
  have hmem : (rx, ry) ∈ boxCoords M := by
    rw [mem_boxCoords_iff]
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hrep : evolve (tiledGrid seed.state R M) T (rx, ry) = false :=
    hT T (Nat.le_refl T) (rx, ry) hmem
  have shiftX : ∀ (k : Int) (z : Coord),
      evolve (tiledGrid seed.state R M) T (coordAdd z (k * (M : Int), 0)) =
        evolve (tiledGrid seed.state R M) T z := by
    intro k
    have hnat : ∀ (n : Nat) (z : Coord),
        evolve (tiledGrid seed.state R M) T (coordAdd z ((n : Int) * (M : Int), 0)) =
          evolve (tiledGrid seed.state R M) T z := by
      intro n
      induction n with
      | zero => intro z; simp [coordAdd_zero]
      | succ m ih =>
        intro z
        have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
        have heq : coordAdd z (((m + 1 : Nat) : Int) * (M : Int), 0) =
            coordAdd (coordAdd z ((m : Int) * (M : Int), 0)) ((M : Int), 0) := by
          rcases z with ⟨zx, zy⟩
          apply Prod.ext
          · dsimp only [coordAdd]; rw [hcast, Int.add_mul, Int.one_mul]; omega
          · dsimp only [coordAdd]; omega
        rw [heq, hperX, ih]
    intro z
    by_cases hk : 0 ≤ k
    · have h := hnat k.toNat z; have hk_eq : (k.toNat : Int) = k := by omega
      rw [hk_eq] at h; exact h
    · have h := hnat (-k).toNat (coordAdd z (k * (M : Int), 0))
      have hk_eq : ((-k).toNat : Int) = -k := by omega
      rw [hk_eq] at h
      have heq : coordAdd (coordAdd z (k * (M : Int), 0)) (-k * (M : Int), 0) = z := by
        rcases z with ⟨zx, zy⟩
        apply Prod.ext
        · dsimp only [coordAdd]; rw [Int.neg_mul]; omega
        · dsimp only [coordAdd]; omega
      rw [heq] at h; exact h.symm
  have shiftY : ∀ (k : Int) (z : Coord),
      evolve (tiledGrid seed.state R M) T (coordAdd z (0, k * (M : Int))) =
        evolve (tiledGrid seed.state R M) T z := by
    intro k
    have hnat : ∀ (n : Nat) (z : Coord),
        evolve (tiledGrid seed.state R M) T (coordAdd z (0, (n : Int) * (M : Int))) =
          evolve (tiledGrid seed.state R M) T z := by
      intro n
      induction n with
      | zero => intro z; simp [coordAdd_zero]
      | succ m ih =>
        intro z
        have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
        have heq : coordAdd z (0, ((m + 1 : Nat) : Int) * (M : Int)) =
            coordAdd (coordAdd z (0, (m : Int) * (M : Int))) (0, (M : Int)) := by
          rcases z with ⟨zx, zy⟩
          apply Prod.ext
          · dsimp only [coordAdd]; omega
          · dsimp only [coordAdd]; rw [hcast, Int.add_mul, Int.one_mul]; omega
        rw [heq, hperY, ih]
    intro z
    by_cases hk : 0 ≤ k
    · have h := hnat k.toNat z; have hk_eq : (k.toNat : Int) = k := by omega
      rw [hk_eq] at h; exact h
    · have h := hnat (-k).toNat (coordAdd z (0, k * (M : Int)))
      have hk_eq : ((-k).toNat : Int) = -k := by omega
      rw [hk_eq] at h
      have heq : coordAdd (coordAdd z (0, k * (M : Int))) (0, -k * (M : Int)) = z := by
        rcases z with ⟨zx, zy⟩
        apply Prod.ext
        · dsimp only [coordAdd]; omega
        · dsimp only [coordAdd]; rw [Int.neg_mul]; omega
      rw [heq] at h; exact h.symm
  have hdivx : (M : Int) * (px / (M : Int)) + rx = px := Int.mul_ediv_add_emod px (M : Int)
  have hdivy : (M : Int) * (py / (M : Int)) + ry = py := Int.mul_ediv_add_emod py (M : Int)
  have hp_eq : (px, py) = coordAdd (coordAdd (rx, ry) ((px / (M : Int)) * (M : Int), 0))
      (0, (py / (M : Int)) * (M : Int)) := by
    apply Prod.ext
    · dsimp only [coordAdd]; rw [Int.mul_comm]; omega
    · dsimp only [coordAdd]; rw [Int.mul_comm]; omega
  rw [hp_eq, shiftY, shiftX, hrep]

/-! ### 第三部分：高度 ≤ 3 与宽度 ≤ 3 无黑洞模式定理（15 态周期 3 防火墙） -/

/-- 关于半整数垂直镜面 `x = 2.5` 的偶对称性：`g (5 - x, y) = g (x, y)`。 -/
def IsMirrorX25 (g : Grid) : Prop :=
  ∀ x y : Int, g (5 - x, y) = g (x, y)

private theorem mir25_shift {g : Grid} (hsym : IsMirrorX25 g) (x y dx dy : Int) :
    g (5 - x + dx, y + dy) = g (x - dx, y + dy) := by
  have heq : (5 - x + dx, y + dy) = (5 - (x - dx), y + dy) := by apply Prod.ext <;> omega
  rw [heq]
  exact hsym (x - dx) (y + dy)

/-- `step` 保持关于 `x = 2.5` 的偶对称性。 -/
theorem step_preserves_mirrorX25 {g : Grid} (hsym : IsMirrorX25 g) :
    IsMirrorX25 (step g) := by
  intro x y
  simp only [step, liveNeighbors, coordAdd]
  rw [hsym x y,
    mir25_shift hsym x y (-1) (-1), mir25_shift hsym x y (-1) 0, mir25_shift hsym x y (-1) 1,
    mir25_shift hsym x y 0 (-1),    mir25_shift hsym x y 0 1,
    mir25_shift hsym x y 1 (-1),    mir25_shift hsym x y 1 0,    mir25_shift hsym x y 1 1]
  have e1 : x - -1 = x + 1 := by omega
  have e2 : x - 0  = x + 0 := by omega
  have e3 : x - 1  = x + -1 := by omega
  rw [e1, e2, e3]
  congr 1
  omega

/-- 15 态垂直周期 3 防火墙不变量：
    - 垂直周期 3，且关于 `x = 2.5` 偶对称；
    - 第 2 列（及其镜像第 3 列）为无限竖排 `2×2` 方块墙 `true, true, false`；
    - 第 1 列全死 `false, false, false`；
    - 第 0 列活细胞总数不等于 1（处于 `{0, 2, 3}` 共 5 种状态之一）。 -/
def WallP3Inv (g : Grid) : Prop :=
  IsSpatiallyPeriodic (0, 3) g ∧
  IsMirrorX25 g ∧
  g (2, 0) = true ∧ g (2, 1) = true ∧ g (2, 2) = false ∧
  g (1, 0) = false ∧ g (1, 1) = false ∧ g (1, 2) = false ∧
  boolToNat (g (0, 0)) + boolToNat (g (0, 1)) + boolToNat (g (0, 2)) ≠ 1

/-- 64 种布尔组合的纯内核引理：若第 0 列活细胞数 ≠ 1 且第 1 列全 0，
    则无论第 -1 列输入 `(b0, b1, b2)` 为何，下一步第 0 列活细胞数仍 ≠ 1！ -/
private theorem col0_popcount_ne_one (b0 b1 b2 a0 a1 a2 : Bool)
    (h : boolToNat a0 + boolToNat a1 + boolToNat a2 ≠ 1) :
    boolToNat (lifeRule a0 (boolToNat b2 + boolToNat b0 + boolToNat b1 +
                            boolToNat a2 + boolToNat a1 + 0 + 0 + 0)) +
    boolToNat (lifeRule a1 (boolToNat b0 + boolToNat b1 + boolToNat b2 +
                            boolToNat a0 + boolToNat a2 + 0 + 0 + 0)) +
    boolToNat (lifeRule a2 (boolToNat b1 + boolToNat b2 + boolToNat b0 +
                            boolToNat a1 + boolToNat a0 + 0 + 0 + 0)) ≠ 1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases a0 <;> cases a1 <;> cases a2 <;>
    simp_all [lifeRule, boolToNat]

private theorem per3_neg1 {g : Grid} (hp : IsSpatiallyPeriodic (0, 3) g) (x : Int) :
    g (x, -1) = g (x, 2) := by
  have h := hp (x, -1)
  have heq : coordAdd (x, -1) (0, 3) = (x, 2) := by apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rw [heq] at h
  exact h.symm

private theorem per3_3 {g : Grid} (hp : IsSpatiallyPeriodic (0, 3) g) (x : Int) :
    g (x, 3) = g (x, 0) := by
  have h := hp (x, 0)
  have heq : coordAdd (x, 0) (0, 3) = (x, 3) := by apply Prod.ext <;> dsimp only [coordAdd] <;> omega
  rwa [heq] at h

/-- **防火墙不变性定理**：`step` 严格保持 `WallP3Inv`！ -/
theorem step_preserves_wallP3Inv {g : Grid} (hinv : WallP3Inv g) :
    WallP3Inv (step g) := by
  rcases hinv with ⟨hper, hmir, h20, h21, h22, h10, h11, h12, hpop⟩
  have h30 : g (3, 0) = true  := by have h := hmir 2 0; exact h.trans h20
  have h31 : g (3, 1) = true  := by have h := hmir 2 1; exact h.trans h21
  have h32 : g (3, 2) = false := by have h := hmir 2 2; exact h.trans h22
  have hper' : IsSpatiallyPeriodic (0, 3) (step g) := evolve_preserves_period hper 1
  have hmir' : IsMirrorX25 (step g) := step_preserves_mirrorX25 hmir
  have h20' : step g (2, 0) = true := by
    change lifeRule (g (2, 0))
      (boolToNat (g (1, -1)) + boolToNat (g (1, 0)) + boolToNat (g (1, 1)) +
       boolToNat (g (2, -1)) + boolToNat (g (2, 1)) +
       boolToNat (g (3, -1)) + boolToNat (g (3, 0)) + boolToNat (g (3, 1))) = true
    rw [per3_neg1 hper 1, per3_neg1 hper 2, per3_neg1 hper 3]
    simp [h10, h11, h12, h20, h21, h22, h30, h31, h32, boolToNat, lifeRule]
  have h21' : step g (2, 1) = true := by
    change lifeRule (g (2, 1))
      (boolToNat (g (1, 0)) + boolToNat (g (1, 1)) + boolToNat (g (1, 2)) +
       boolToNat (g (2, 0)) + boolToNat (g (2, 2)) +
       boolToNat (g (3, 0)) + boolToNat (g (3, 1)) + boolToNat (g (3, 2))) = true
    simp [h10, h11, h12, h20, h21, h22, h30, h31, h32, boolToNat, lifeRule]
  have h22' : step g (2, 2) = false := by
    change lifeRule (g (2, 2))
      (boolToNat (g (1, 1)) + boolToNat (g (1, 2)) + boolToNat (g (1, 3)) +
       boolToNat (g (2, 1)) + boolToNat (g (2, 3)) +
       boolToNat (g (3, 1)) + boolToNat (g (3, 2)) + boolToNat (g (3, 3))) = false
    rw [per3_3 hper 1, per3_3 hper 2, per3_3 hper 3]
    simp [h10, h11, h12, h20, h21, h22, h30, h31, h32, boolToNat, lifeRule]
  have h10' : step g (1, 0) = false := by
    change lifeRule (g (1, 0))
      (boolToNat (g (0, -1)) + boolToNat (g (0, 0)) + boolToNat (g (0, 1)) +
       boolToNat (g (1, -1)) + boolToNat (g (1, 1)) +
       boolToNat (g (2, -1)) + boolToNat (g (2, 0)) + boolToNat (g (2, 1))) = false
    rw [per3_neg1 hper 0, per3_neg1 hper 1, per3_neg1 hper 2]
    simp only [h10, h11, h12, h20, h21, h22, boolToNat, lifeRule, Bool.false_eq_true, ↓reduceIte,
      beq_eq_false_iff_ne]
    simp only [boolToNat] at hpop
    cases h0 : g (0, 0) <;> cases h1 : g (0, 1) <;> cases h2 : g (0, 2) <;> simp_all
  have h11' : step g (1, 1) = false := by
    change lifeRule (g (1, 1))
      (boolToNat (g (0, 0)) + boolToNat (g (0, 1)) + boolToNat (g (0, 2)) +
       boolToNat (g (1, 0)) + boolToNat (g (1, 2)) +
       boolToNat (g (2, 0)) + boolToNat (g (2, 1)) + boolToNat (g (2, 2))) = false
    simp only [h10, h11, h12, h20, h21, h22, boolToNat, lifeRule, Bool.false_eq_true, ↓reduceIte,
      beq_eq_false_iff_ne]
    simp only [boolToNat] at hpop
    cases h0 : g (0, 0) <;> cases h1 : g (0, 1) <;> cases h2 : g (0, 2) <;> simp_all
  have h12' : step g (1, 2) = false := by
    change lifeRule (g (1, 2))
      (boolToNat (g (0, 1)) + boolToNat (g (0, 2)) + boolToNat (g (0, 3)) +
       boolToNat (g (1, 1)) + boolToNat (g (1, 3)) +
       boolToNat (g (2, 1)) + boolToNat (g (2, 2)) + boolToNat (g (2, 3))) = false
    rw [per3_3 hper 0, per3_3 hper 1, per3_3 hper 2]
    simp only [h10, h11, h12, h20, h21, h22, boolToNat, lifeRule, Bool.false_eq_true, ↓reduceIte,
      beq_eq_false_iff_ne]
    simp only [boolToNat] at hpop
    cases h0 : g (0, 0) <;> cases h1 : g (0, 1) <;> cases h2 : g (0, 2) <;> simp_all
  have hpop' : boolToNat (step g (0, 0)) + boolToNat (step g (0, 1)) + boolToNat (step g (0, 2)) ≠ 1 := by
    have hs0 : step g (0, 0) = lifeRule (g (0, 0))
        (boolToNat (g (-1, 2)) + boolToNat (g (-1, 0)) + boolToNat (g (-1, 1)) +
         boolToNat (g (0, 2)) + boolToNat (g (0, 1)) + 0 + 0 + 0) := by
      change lifeRule (g (0, 0))
        (boolToNat (g (-1, -1)) + boolToNat (g (-1, 0)) + boolToNat (g (-1, 1)) +
         boolToNat (g (0, -1)) + boolToNat (g (0, 1)) +
         boolToNat (g (1, -1)) + boolToNat (g (1, 0)) + boolToNat (g (1, 1))) = _
      rw [per3_neg1 hper (-1), per3_neg1 hper 0, per3_neg1 hper 1]
      simp [h10, h11, h12, boolToNat]
    have hs1 : step g (0, 1) = lifeRule (g (0, 1))
        (boolToNat (g (-1, 0)) + boolToNat (g (-1, 1)) + boolToNat (g (-1, 2)) +
         boolToNat (g (0, 0)) + boolToNat (g (0, 2)) + 0 + 0 + 0) := by
      change lifeRule (g (0, 1))
        (boolToNat (g (-1, 0)) + boolToNat (g (-1, 1)) + boolToNat (g (-1, 2)) +
         boolToNat (g (0, 0)) + boolToNat (g (0, 2)) +
         boolToNat (g (1, 0)) + boolToNat (g (1, 1)) + boolToNat (g (1, 2))) = _
      simp [h10, h11, h12, boolToNat]
    have hs2 : step g (0, 2) = lifeRule (g (0, 2))
        (boolToNat (g (-1, 1)) + boolToNat (g (-1, 2)) + boolToNat (g (-1, 0)) +
         boolToNat (g (0, 1)) + boolToNat (g (0, 0)) + 0 + 0 + 0) := by
      change lifeRule (g (0, 2))
        (boolToNat (g (-1, 1)) + boolToNat (g (-1, 2)) + boolToNat (g (-1, 3)) +
         boolToNat (g (0, 1)) + boolToNat (g (0, 3)) +
         boolToNat (g (1, 1)) + boolToNat (g (1, 2)) + boolToNat (g (1, 3))) = _
      rw [per3_3 hper (-1), per3_3 hper 0, per3_3 hper 1]
      simp [h10, h11, h12, boolToNat]
    rw [hs0, hs1, hs2]
    exact col0_popcount_ne_one (g (-1, 0)) (g (-1, 1)) (g (-1, 2)) (g (0, 0)) (g (0, 1)) (g (0, 2)) hpop
  exact ⟨hper', hmir', h20', h21', h22', h10', h11', h12', hpop'⟩

theorem evolve_preserves_wallP3Inv {g : Grid} (hinv : WallP3Inv g) (t : Nat) :
    WallP3Inv (evolve g t) := by
  induction t with
  | zero => exact hinv
  | succ k ih => exact step_preserves_wallP3Inv ih

/-- 构造嵌入任意高度 ≤ 3 种子的垂直周期 3 + 镜像防火墙初始格局。 -/
private def halfWallP3 (seed : FiniteSeed) (R : Nat) (y₀ : Int) (x y : Int) : Bool :=
  if x ≤ -1 then
    seed.state (x + (R : Int) + 1, (y % 3) + y₀)
  else if x == 2 then
    decide (y % 3 != 2)
  else
    false

private def wallGridP3 (seed : FiniteSeed) (R : Nat) (y₀ : Int) : Grid :=
  fun p =>
    if p.1 ≤ 2 then halfWallP3 seed R y₀ p.1 p.2
    else halfWallP3 seed R y₀ (5 - p.1) p.2

/-- **定理 5A（高度 ≤ 3 无黑洞模式定理）**：
    标准康威生命游戏（B3/S23）中，不存在任何高度 ≤ 3（纵坐标跨度 ≤ 2，横向长度任意！）的对抗性黑洞模式。 -/
theorem no_height3_blackHole_pattern (seed : FiniteSeed)
    (hheight : ∃ y₀ : Int, ∀ p ∈ seed.domain, y₀ ≤ p.2 ∧ p.2 ≤ y₀ + 2) :
    ¬ IsBlackHolePattern seed := by
  intro hbh
  rcases hheight with ⟨y₀, hy₀⟩
  rcases exists_box_bound seed.domain with ⟨R, hR⟩
  let g : Grid := wallGridP3 seed R y₀
  have hinv : WallP3Inv g := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      rcases p with ⟨px, py⟩
      simp only [g, wallGridP3, coordAdd, Int.add_zero, halfWallP3]
      have hmod : (py + 3) % 3 = py % 3 := by omega
      simp [hmod]
    · intro x y
      simp only [g, wallGridP3]
      by_cases hx : x ≤ 2
      · have hx' : ¬ (5 - x ≤ 2) := by omega
        have hback : 5 - (5 - x) = x := by omega
        simp [hx, hx', hback]
      · have hx' : 5 - x ≤ 2 := by omega
        simp [hx, hx']
    · simp [g, wallGridP3, halfWallP3]
    · simp [g, wallGridP3, halfWallP3]
    · simp [g, wallGridP3, halfWallP3]
    · simp [g, wallGridP3, halfWallP3]
    · simp [g, wallGridP3, halfWallP3]
    · simp [g, wallGridP3, halfWallP3]
    · simp [g, wallGridP3, halfWallP3, boolToNat]
  let shift : Coord := (-(R : Int) - 1, -y₀)
  let c : Grid := translate shift g
  have hc : MatchesSeed seed c := by
    intro p hp
    rcases p with ⟨px, py⟩
    have hpx : px ≤ (R : Int) := (hR (px, py) hp).2.1
    have hpy := hy₀ (px, py) hp
    simp only [c, translate, coordAdd, shift, g, wallGridP3]
    have hle2 : px + (-(R : Int) - 1) ≤ 2 := by omega
    have hle1 : px + (-(R : Int) - 1) ≤ -1 := by omega
    simp only [hle2, ↓reduceIte, halfWallP3, hle1]
    have hmod : (py + -y₀) % 3 = py - y₀ := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    congr 1
    apply Prod.ext <;> omega
  let target : Coord := (2 + (R : Int) + 1, y₀)
  rcases hbh c hc target with ⟨S, hS⟩
  have hfalse : evolve c S target = false := hS S (Nat.le_refl S)
  have htrans : evolve c S target = evolve g S (2, 0) := by
    rw [evolve_translate shift g S target]
    congr 1
    apply Prod.ext <;> dsimp only [coordAdd, target, shift] <;> omega
  have htrue : evolve g S (2, 0) = true := (evolve_preserves_wallP3Inv hinv S).2.2.1
  rw [htrans, htrue] at hfalse
  cases hfalse

/-- D₄ 对称在任意代次 `t` 上的等变性。 -/
theorem evolve_d4_equivariant (s : D4) (g : Grid) (t : Nat) :
    ∀ p : Coord, evolve (fun q => g (s.apply q)) t p = evolve g t (s.apply p) := by
  induction t with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    change step (evolve (fun q => g (s.apply q)) k) p = step (evolve g k) (s.apply p)
    rw [step_congr (g₂ := fun q => evolve g k (s.apply q)) ih p]
    exact D4.step_d4_equivariant s (evolve g k) p

/-- **定理 5B（宽度 ≤ 3 无黑洞模式定理）**：
    由 D₄ 90° 旋转等变性，标准 B3/S23 中也不存在任何宽度 ≤ 3（横坐标跨度 ≤ 2，纵向高度任意！）的对抗性黑洞模式。 -/
theorem no_width3_blackHole_pattern (seed : FiniteSeed)
    (hwidth : ∃ x₀ : Int, ∀ p ∈ seed.domain, x₀ ≤ p.1 ∧ p.1 ≤ x₀ + 2) :
    ¬ IsBlackHolePattern seed := by
  intro hbh
  rcases hwidth with ⟨x₀, hx₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot90.apply
      state  := fun q => seed.state (D4.rot270.apply q) }
  have hrot_height : ∃ y₀ : Int, ∀ q ∈ rotSeed.domain, y₀ ≤ q.2 ∧ q.2 ≤ y₀ + 2 := by
    refine ⟨x₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨px, py⟩
    have := hx₀ (px, py) hp
    simpa [D4.apply] using this
  apply no_height3_blackHole_pattern rotSeed hrot_height
  intro c hc
  let c' : Grid := fun p => c (D4.rot90.apply p)
  have hc' : MatchesSeed seed c' := by
    intro p hp
    have hmem : D4.rot90.apply p ∈ rotSeed.domain := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := hc (D4.rot90.apply p) hmem
    dsimp only [rotSeed] at h
    have hinv : D4.rot270.apply (D4.rot90.apply p) = p := D4.apply_inv_left D4.rot90 p
    rw [hinv] at h
    exact h
  intro y
  rcases hbh c' hc' (D4.rot270.apply y) with ⟨S, hS⟩
  refine ⟨S, fun t ht => ?_⟩
  have h := hS t ht
  rw [evolve_d4_equivariant D4.rot90 c t (D4.rot270.apply y)] at h
  have hinv : D4.rot90.apply (D4.rot270.apply y) = y := D4.apply_inv_right D4.rot90 y
  rwa [hinv] at h

/-! ### 第四部分：Baire 纲一致永久死核归约定理（纯 Lean 4 康托空间证明） -/

/-- 将格局 `c` 限制在有限正方形盒 `[-R, R]²` 上得到的有限种子。 -/
def boxSeed (R : Nat) (c : Grid) : FiniteSeed :=
  { domain := boxCoords R, state := c }

/-- 格局 `c'` 与 `c` 在 `[-R, R]²` 上一致，当且仅当 `c'` 匹配 `boxSeed R c`。 -/
theorem matches_boxSeed_iff (R : Nat) (c c' : Grid) :
    MatchesSeed (boxSeed R c) c' ↔ ∀ p : Coord, InBox R p → c' p = c p := by
  simp only [MatchesSeed, boxSeed, mem_boxCoords_iff]

/-- **定理 6（Baire 纲一致永久死核归约定理）**：
    若标准 B3/S23 中存在任意对抗性黑洞模式 `seed`，则对任意给定目标盒半径 `K : Nat`，
    必存在 `seed` 的某个有限盒扩张 `seed'` 以及**统一时刻 `T : Nat`**，
    使得对**一切**匹配 `seed'` 的外部背景 `c`、**一切** `t ≥ T` 和**一切** `p ∈ [-K, K]²`，
    恒有 `evolve c t p = false`！ -/
theorem blackHole_has_uniform_dead_core {seed : FiniteSeed}
    (hbh : IsBlackHolePattern seed) (K : Nat) :
    ∃ (R' : Nat) (base : Grid) (T : Nat),
      MatchesSeed seed base ∧
      (∀ p ∈ seed.domain, InBox R' p) ∧
      ∀ c : Grid, MatchesSeed (boxSeed R' base) c →
        ∀ t : Nat, t ≥ T → ∀ p : Coord, InBox K p → evolve c t p = false := by
  exact Classical.byContradiction fun hno => by
    have hstep : ∀ (R' : Nat) (base : Grid) (T : Nat),
        MatchesSeed seed base → (∀ p ∈ seed.domain, InBox R' p) →
        ∃ (c : Grid) (t : Nat) (p : Coord),
          MatchesSeed (boxSeed R' base) c ∧ t ≥ T ∧ InBox K p ∧ evolve c t p = true := by
      intro R' base T hmatch hdom
      exact Classical.byContradiction fun hnone =>
        hno ⟨R', base, T, hmatch, hdom, fun c hc t ht p hp =>
          match hval : evolve c t p with
          | false => rfl
          | true => False.elim (hnone ⟨c, t, p, hc, ht, hp, hval⟩)⟩
    let State := { st : Nat × Grid // MatchesSeed seed st.2 ∧ ∀ p ∈ seed.domain, InBox st.1 p }
    let initState : State :=
      ⟨(domainRadius seed.domain, seed.state), fun _ _ => rfl, mem_domain_inBox seed.domain⟩
    let nextState : Nat → State → State := fun n st =>
      let R' := st.val.1
      let base := st.val.2
      let hex := hstep R' base n st.property.1 st.property.2
      let c_next := Classical.choose hex
      let hex1 := Classical.choose_spec hex
      let t_next := Classical.choose hex1
      let hex2 := Classical.choose_spec hex1
      let _p_next := Classical.choose hex2
      let hprop := Classical.choose_spec hex2
      let R_next := max (R' + 1) (K + t_next + 1)
      have hmatch_next : MatchesSeed seed c_next := by
        intro q hq
        have hqR : InBox R' q := st.property.2 q hq
        rw [(matches_boxSeed_iff R' base c_next).mp hprop.1 q hqR]
        exact st.property.1 q hq
      have hdom_next : ∀ q ∈ seed.domain, InBox R_next q := by
        intro q hq
        rcases st.property.2 q hq with ⟨a, b, c1, d⟩
        refine ⟨by omega, by omega, by omega, by omega⟩
      ⟨(R_next, c_next), hmatch_next, hdom_next⟩
    let seq : Nat → State := Nat.rec initState (fun n st => nextState n st)
    have hR_inc : ∀ n : Nat, (seq n).val.1 + 1 ≤ (seq (n + 1)).val.1 := by
      intro n
      change (seq n).val.1 + 1 ≤ max ((seq n).val.1 + 1) _
      omega
    have hR_ge : ∀ n : Nat, n ≤ (seq n).val.1 := by
      intro n
      induction n with
      | zero => omega
      | succ m ih =>
        have h := hR_inc m
        omega
    have hR_mono : ∀ m n : Nat, m ≤ n → (seq m).val.1 ≤ (seq n).val.1 := by
      intro m n hmn
      induction hmn with
      | refl => exact Nat.le_refl _
      | @step k _ ih =>
        have h := hR_inc k
        change (seq m).val.1 ≤ (seq (k + 1)).val.1
        omega
    have hagree_step : ∀ n : Nat, ∀ q : Coord, InBox (seq n).val.1 q →
        (seq (n + 1)).val.2 q = (seq n).val.2 q := by
      intro n q hq
      let st := seq n
      let hex := hstep st.val.1 st.val.2 n st.property.1 st.property.2
      let hex1 := Classical.choose_spec hex
      let hex2 := Classical.choose_spec hex1
      let hprop := Classical.choose_spec hex2
      exact (matches_boxSeed_iff st.val.1 st.val.2 (Classical.choose hex)).mp hprop.1 q hq
    have hagree : ∀ m n : Nat, m ≤ n → ∀ q : Coord, InBox (seq m).val.1 q →
        (seq n).val.2 q = (seq m).val.2 q := by
      intro m n hmn
      induction hmn with
      | refl => intro _ _; rfl
      | @step k hmk ih =>
        intro q hq
        have hqk : InBox (seq k).val.1 q := by
          have hle := hR_mono m k hmk
          rcases hq with ⟨a, b, c1, d⟩
          refine ⟨by omega, by omega, by omega, by omega⟩
        rw [hagree_step k q hqk, ih q hq]
    let c_lim : Grid := fun q => (seq (max q.1.natAbs q.2.natAbs)).val.2 q
    have hlim_agree : ∀ n : Nat, ∀ q : Coord, InBox (seq n).val.1 q →
        c_lim q = (seq n).val.2 q := by
      intro n q hq
      let idx := max q.1.natAbs q.2.natAbs
      dsimp only [c_lim]
      by_cases hle : n ≤ idx
      · exact hagree n idx hle q hq
      · have hle' : idx ≤ n := by omega
        have hq_idx : InBox (seq idx).val.1 q := by
          have hge := hR_ge idx
          simp only [InBox]
          refine ⟨by omega, by omega, by omega, by omega⟩
        exact (hagree idx n hle' q hq_idx).symm
    have hlim_match : MatchesSeed seed c_lim := by
      intro q hq
      rw [hlim_agree 0 q (initState.property.2 q hq)]
      exact initState.property.1 q hq
    rcases eventually_dead_on_list_obs (hbh c_lim hlim_match) (boxCoords K) with ⟨T_all, hTall⟩
    let st := seq T_all
    let hex := hstep st.val.1 st.val.2 T_all st.property.1 st.property.2
    let c_next := Classical.choose hex
    let hex1 := Classical.choose_spec hex
    let t_next := Classical.choose hex1
    let hex2 := Classical.choose_spec hex1
    let p_next := Classical.choose hex2
    let hprop := Classical.choose_spec hex2
    have hR1 : K + t_next + 1 ≤ (seq (T_all + 1)).val.1 := by
      change K + t_next + 1 ≤ max (st.val.1 + 1) (K + t_next + 1)
      omega
    have hcone : ∀ δ : Coord, InBox t_next δ →
        c_lim (coordAdd p_next δ) = c_next (coordAdd p_next δ) := by
      intro δ hδ
      have hin : InBox (seq (T_all + 1)).val.1 (coordAdd p_next δ) := by
        have hp_box : InBox K p_next := hprop.2.2.1
        rcases hp_box with ⟨a1, b1, c1, d1⟩
        rcases hδ with ⟨a2, b2, c2, d2⟩
        simp only [InBox, coordAdd]
        refine ⟨by omega, by omega, by omega, by omega⟩
      exact hlim_agree (T_all + 1) (coordAdd p_next δ) hin
    have hlim_true : evolve c_lim t_next p_next = true := by
      rw [evolve_local_agree t_next p_next hcone]
      exact hprop.2.2.2
    have hlim_false : evolve c_lim t_next p_next = false :=
      hTall t_next hprop.2.1 p_next ((mem_boxCoords_iff K p_next).mpr hprop.2.2.1)
    rw [hlim_false] at hlim_true
    cases hlim_true

/-! ### 第五部分：三值 Kleene 逻辑 c/2 必然侵蚀定理 -/

/-- 三值 Kleene 逻辑单元格状态：`dead`（确定死）、`alive`（确定活）、`unknown`（对手未知）。 -/
inductive TriVal where
  | dead
  | alive
  | unknown
  deriving DecidableEq, Repr

abbrev TriGrid := Coord → TriVal

def triMin : TriVal → Nat
  | .alive => 1
  | _      => 0

def triMax : TriVal → Nat
  | .dead => 0
  | _     => 1

/-- B3/S23 的精确三值 Kleene 局部转移：
    仅当所有与未知位兼容的二值实现给出相同输出时输出确定值，否则输出 `unknown`。 -/
def triLifeRule (c : TriVal) (minN maxN : Nat) : TriVal :=
  match c with
  | .alive =>
    if 2 ≤ minN && maxN ≤ 3 then .alive
    else if maxN < 2 || minN > 3 then .dead
    else .unknown
  | .dead =>
    if minN == 3 && maxN == 3 then .alive
    else if maxN < 3 || minN > 3 then .dead
    else .unknown
  | .unknown =>
    if minN == 3 && maxN == 3 then .alive
    else if maxN < 2 || minN > 3 then .dead
    else .unknown

def triMinNeighbors (g : TriGrid) (p : Coord) : Nat :=
  triMin (g (coordAdd p (-1, -1))) + triMin (g (coordAdd p (-1, 0))) + triMin (g (coordAdd p (-1, 1))) +
  triMin (g (coordAdd p (0, -1)))  + triMin (g (coordAdd p (0, 1)))  +
  triMin (g (coordAdd p (1, -1)))  + triMin (g (coordAdd p (1, 0)))  + triMin (g (coordAdd p (1, 1)))

def triMaxNeighbors (g : TriGrid) (p : Coord) : Nat :=
  triMax (g (coordAdd p (-1, -1))) + triMax (g (coordAdd p (-1, 0))) + triMax (g (coordAdd p (-1, 1))) +
  triMax (g (coordAdd p (0, -1)))  + triMax (g (coordAdd p (0, 1)))  +
  triMax (g (coordAdd p (1, -1)))  + triMax (g (coordAdd p (1, 0)))  + triMax (g (coordAdd p (1, 1)))

def triStep (g : TriGrid) : TriGrid :=
  fun p => triLifeRule (g p) (triMinNeighbors g p) (triMaxNeighbors g p)

def triEvolve (g : TriGrid) : Nat → TriGrid
  | 0 => g
  | t + 1 => triStep (triEvolve g t)

/-- 辅助引理：若 `minN ≤ 3`、`maxN ≥ 3` 且 `maxN - minN ≥ 3`，则 `triLifeRule` 必输出 `unknown`。 -/
private theorem triLifeRule_unknown_of_spread (c : TriVal) (minN maxN : Nat)
    (hmin : minN ≤ 3) (hmax : maxN ≥ 3) (hspread : minN + 3 ≤ maxN) :
    triLifeRule c minN maxN = .unknown := by
  have h1 : (2 ≤ minN && maxN ≤ 3) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have h2 : (maxN < 2 || minN > 3) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have h3 : (minN == 3 && maxN == 3) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
  have h4 : (maxN < 3 || minN > 3) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  cases c <;> simp [triLifeRule, h1, h2, h3, h4]

/-- 辅助引理：若 `maxN - minN ≥ 3`，则 `triLifeRule` 永不输出 `alive`。 -/
private theorem triLifeRule_ne_alive_of_spread (c : TriVal) (minN maxN : Nat)
    (hspread : minN + 3 ≤ maxN) :
    triLifeRule c minN maxN ≠ .alive := by
  have h1 : (2 ≤ minN && maxN ≤ 3) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have h3 : (minN == 3 && maxN == 3) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
  cases c
  · simp only [triLifeRule, h3, Bool.false_eq_true, ↓reduceIte]
    split <;> intro h <;> cases h
  · simp only [triLifeRule, h1, Bool.false_eq_true, ↓reduceIte]
    split <;> intro h <;> cases h
  · simp only [triLifeRule, h3, Bool.false_eq_true, ↓reduceIte]
    split <;> intro h <;> cases h

private theorem triMin_le_triMax (v : TriVal) : triMin v ≤ triMax v := by
  cases v <;> decide

private theorem triMin_le_one (v : TriVal) : triMin v ≤ 1 := by
  cases v <;> decide

private theorem triMin_unknown : triMin .unknown = 0 := rfl
private theorem triMax_unknown : triMax .unknown = 1 := rfl

private theorem triMin_eq_zero_of_ne_alive {v : TriVal} (h : v ≠ .alive) : triMin v = 0 := by
  cases v with
  | dead => rfl
  | unknown => rfl
  | alive => exact False.elim (h rfl)

/-- 单步半平面侵蚀：若所有 `x < a` 均为 `unknown`，则 2 步后所有 `x < a + 1` 全部变为 `unknown`！ -/
theorem triStep_two_erodes_column {g : TriGrid} {a : Int}
    (hunk : ∀ x y : Int, x < a → g (x, y) = .unknown) :
    ∀ x y : Int, x < a + 1 → triStep (triStep g) (x, y) = .unknown := by
  have h1_not_alive : ∀ x y : Int, x ≤ a → triStep g (x, y) ≠ .alive := by
    intro x y hx
    have hl1 : g (coordAdd (x, y) (-1, -1)) = .unknown := hunk (x + -1) (y + -1) (by omega)
    have hl2 : g (coordAdd (x, y) (-1, 0))  = .unknown := hunk (x + -1) (y + 0)  (by omega)
    have hl3 : g (coordAdd (x, y) (-1, 1))  = .unknown := hunk (x + -1) (y + 1)  (by omega)
    apply triLifeRule_ne_alive_of_spread
    simp only [triMinNeighbors, triMaxNeighbors, hl1, hl2, hl3, triMin_unknown, triMax_unknown]
    have h4 := triMin_le_triMax (g (coordAdd (x, y) (0, -1)))
    have h5 := triMin_le_triMax (g (coordAdd (x, y) (0, 1)))
    have h6 := triMin_le_triMax (g (coordAdd (x, y) (1, -1)))
    have h7 := triMin_le_triMax (g (coordAdd (x, y) (1, 0)))
    have h8 := triMin_le_triMax (g (coordAdd (x, y) (1, 1)))
    omega
  have h1_unk : ∀ x y : Int, x < a → triStep g (x, y) = .unknown := by
    intro x y hx
    have hl1 : g (coordAdd (x, y) (-1, -1)) = .unknown := hunk (x + -1) (y + -1) (by omega)
    have hl2 : g (coordAdd (x, y) (-1, 0))  = .unknown := hunk (x + -1) (y + 0)  (by omega)
    have hl3 : g (coordAdd (x, y) (-1, 1))  = .unknown := hunk (x + -1) (y + 1)  (by omega)
    have hm1 : g (coordAdd (x, y) (0, -1))  = .unknown := hunk (x + 0)  (y + -1) (by omega)
    have hm2 : g (coordAdd (x, y) (0, 1))   = .unknown := hunk (x + 0)  (y + 1)  (by omega)
    apply triLifeRule_unknown_of_spread
    · simp only [triMinNeighbors, hl1, hl2, hl3, hm1, hm2, triMin_unknown]
      have h6 := triMin_le_one (g (coordAdd (x, y) (1, -1)))
      have h7 := triMin_le_one (g (coordAdd (x, y) (1, 0)))
      have h8 := triMin_le_one (g (coordAdd (x, y) (1, 1)))
      omega
    · simp only [triMaxNeighbors, hl1, hl2, hl3, hm1, hm2, triMax_unknown]; omega
    · simp only [triMinNeighbors, triMaxNeighbors, hl1, hl2, hl3, hm1, hm2,
        triMin_unknown, triMax_unknown]
      have h6 := triMin_le_triMax (g (coordAdd (x, y) (1, -1)))
      have h7 := triMin_le_triMax (g (coordAdd (x, y) (1, 0)))
      have h8 := triMin_le_triMax (g (coordAdd (x, y) (1, 1)))
      omega
  intro x y hx
  have hl1 : triStep g (coordAdd (x, y) (-1, -1)) = .unknown := h1_unk (x + -1) (y + -1) (by omega)
  have hl2 : triStep g (coordAdd (x, y) (-1, 0))  = .unknown := h1_unk (x + -1) (y + 0)  (by omega)
  have hl3 : triStep g (coordAdd (x, y) (-1, 1))  = .unknown := h1_unk (x + -1) (y + 1)  (by omega)
  have hm1 : triMin (triStep g (coordAdd (x, y) (0, -1))) = 0 :=
    triMin_eq_zero_of_ne_alive (h1_not_alive (x + 0) (y + -1) (by omega))
  have hm2 : triMin (triStep g (coordAdd (x, y) (0, 1))) = 0 :=
    triMin_eq_zero_of_ne_alive (h1_not_alive (x + 0) (y + 1) (by omega))
  apply triLifeRule_unknown_of_spread
  · simp only [triMinNeighbors, hl1, hl2, hl3, hm1, hm2, triMin_unknown]
    have h6 := triMin_le_one (triStep g (coordAdd (x, y) (1, -1)))
    have h7 := triMin_le_one (triStep g (coordAdd (x, y) (1, 0)))
    have h8 := triMin_le_one (triStep g (coordAdd (x, y) (1, 1)))
    omega
  · simp only [triMaxNeighbors, hl1, hl2, hl3, triMax_unknown]; omega
  · simp only [triMinNeighbors, triMaxNeighbors, hl1, hl2, hl3, triMin_unknown, triMax_unknown]
    have h4 := triMin_le_triMax (triStep g (coordAdd (x, y) (0, -1)))
    have h5 := triMin_le_triMax (triStep g (coordAdd (x, y) (0, 1)))
    have h6 := triMin_le_triMax (triStep g (coordAdd (x, y) (1, -1)))
    have h7 := triMin_le_triMax (triStep g (coordAdd (x, y) (1, 0)))
    have h8 := triMin_le_triMax (triStep g (coordAdd (x, y) (1, 1)))
    omega

/-- **定理 7（三值 Kleene 逻辑 c/2 必然侵蚀定理）**：
    若初始时刻左半平面 `x < 0` 全部为 `unknown`，则在三值 Kleene 逻辑的 B3/S23 演化下，
    对任意 `k : Nat`，在第 `2 * k` 代时所有 `x < k` 必然全部退化为 `unknown`！ -/
theorem kleene3_erosion_half_c {g : TriGrid}
    (hunk : ∀ x y : Int, x < 0 → g (x, y) = .unknown) (k : Nat) :
    ∀ x y : Int, x < (k : Int) → triEvolve g (2 * k) (x, y) = .unknown := by
  induction k with
  | zero =>
    intro x y hx
    exact hunk x y (by omega)
  | succ m ih =>
    have hstep2 : 2 * (m + 1) = (2 * m) + 2 := by omega
    rw [hstep2]
    intro x y hx
    change triStep (triStep (triEvolve g (2 * m))) (x, y) = .unknown
    exact triStep_two_erodes_column ih x y (by omega)

/-! ### 第六部分：45° 对角线宽 ≤ 3 无黑洞模式定理（1 态静态 Tub 对角大坝） -/

/-- 沿对角线方向周期 `(4, -4)` 不变性（使 `x - y` 具有周期 8）。 -/
def IsDiagPeriodic8 (g : Grid) : Prop :=
  ∀ x y : Int, g (x + 4, y - 4) = g (x, y)

/-- 关于主对角线 `x - y = 0` 的偶对称性：`g (y, x) = g (x, y)`。 -/
def IsDiagMirror0 (g : Grid) : Prop :=
  ∀ x y : Int, g (y, x) = g (x, y)

/-- 由 `(4, -4)` 周期性与 `x - y = 0` 偶对称性导出关于 `x - y = 4` 的偶对称性。 -/
private theorem diag_mirror4_of_inv {g : Grid}
    (hper : IsDiagPeriodic8 g) (hmir : IsDiagMirror0 g) (x y : Int) :
    g (y + 4, x - 4) = g (x, y) := by
  rw [hper y x, hmir x y]

/-- `step` 保持沿 `(4, -4)` 的空间周期性。 -/
theorem step_preserves_diagPeriodic8 {g : Grid} (hper : IsDiagPeriodic8 g) :
    IsDiagPeriodic8 (step g) := by
  intro x y
  have heq : translate (4, -4) g = g := by
    funext q; rcases q with ⟨qx, qy⟩; exact hper qx qy
  have h := step_translate (4, -4) g (x, y)
  rw [heq] at h
  exact h.symm

/-- `step` 保持关于主对角线 `x - y = 0` 的偶对称性。 -/
theorem step_preserves_diagMirror0 {g : Grid} (hmir : IsDiagMirror0 g) :
    IsDiagMirror0 (step g) := by
  intro x y
  have heq : (fun q => g (D4.flipDiag.apply q)) = g := by
    funext q; rcases q with ⟨qx, qy⟩; exact hmir qx qy
  have h := D4.step_d4_equivariant D4.flipDiag g (x, y)
  rw [heq] at h
  exact h.symm

/-- 中心在 `(4, 4)` 的标准 B3/S23 静物「浴盆（Tub）」指示函数：
    4 个活细胞 `(4, 3), (5, 4), (3, 4), (4, 5)`。 -/
def tub4 (p : Coord) : Bool :=
  p == (4, 3) || p == (5, 4) || p == (3, 4) || p == (4, 5)

/-- 45° 对角通道 `1 ≤ x - y ≤ 3` 的静态 Tub 大坝不变式：
    - 沿 `x - y` 周期 8 且关于 `x - y = 0`（及 `x - y = 4`）偶对称；
    - 两条对角沟槽 `x - y = 0` 与 `x - y = 4` 保持全死；
    - 通道后半段 `1 ≤ x - y ≤ 3 ∧ 1 ≤ x + y` 中仅 `(4, 3)` 与 `(5, 4)` 为活细胞（与其镜像构成完整 Tub），
      通道前半段 `x + y ≤ 0` 完全自由可嵌入任意长窄种子！ -/
def DiagH3Inv (g : Grid) : Prop :=
  IsDiagPeriodic8 g ∧
  IsDiagMirror0 g ∧
  (∀ x y : Int, x - y = 0 → g (x, y) = false) ∧
  (∀ x y : Int, x - y = 4 → g (x, y) = false) ∧
  (∀ x y : Int, 1 ≤ x - y → x - y ≤ 3 → 1 ≤ x + y →
    g (x, y) = ((x, y) == (4, 3) || (x, y) == (5, 4)))

private theorem coord_beq_false {a b c d : Int} (h : a ≠ c ∨ b ≠ d) :
    ((a, b) == (c, d)) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
  omega

/-- 在 `DiagH3Inv` 下，整个区域 `-1 ≤ x - y ≤ 5 ∧ 1 ≤ x + y` 上格局精确等于 `tub4`。 -/
private theorem diagH3Inv_band_eq_tub4 {g : Grid} (h : DiagH3Inv g)
    (x y : Int) (hd1 : -1 ≤ x - y) (hd2 : x - y ≤ 5) (hu : 1 ≤ x + y) :
    g (x, y) = tub4 (x, y) := by
  rcases h with ⟨hper, hmir, hgut0, hgut4, hch⟩
  by_cases h0 : x - y = 0
  · rw [hgut0 x y h0]
    unfold tub4
    rw [coord_beq_false (by omega), coord_beq_false (by omega),
      coord_beq_false (by omega), coord_beq_false (by omega)]
    rfl
  · by_cases h4 : x - y = 4
    · rw [hgut4 x y h4]
      unfold tub4
      rw [coord_beq_false (by omega), coord_beq_false (by omega),
        coord_beq_false (by omega), coord_beq_false (by omega)]
      rfl
    · by_cases hm1 : x - y = -1
      · rw [← hmir x y, hch y x (by omega) (by omega) (by omega)]
        unfold tub4
        rw [coord_beq_false (a := x) (b := y) (c := 4) (d := 3) (by omega),
          coord_beq_false (a := x) (b := y) (c := 5) (d := 4) (by omega)]
        have h1 : ((y, x) == (4, 3)) = ((x, y) == (3, 4)) := by
          by_cases hx3 : x = 3
          · by_cases hy4 : y = 4
            · subst hx3; subst hy4; rfl
            · rw [coord_beq_false (by omega), coord_beq_false (by omega)]
          · rw [coord_beq_false (by omega), coord_beq_false (by omega)]
        have h2 : ((y, x) == (5, 4)) = ((x, y) == (4, 5)) := by
          by_cases hx4 : x = 4
          · by_cases hy5 : y = 5
            · subst hx4; subst hy5; rfl
            · rw [coord_beq_false (by omega), coord_beq_false (by omega)]
          · rw [coord_beq_false (by omega), coord_beq_false (by omega)]
        rw [h1, h2]; simp
      · by_cases h5 : x - y = 5
        · rw [← diag_mirror4_of_inv hper hmir x y,
            hch (y + 4) (x - 4) (by omega) (by omega) (by omega)]
          unfold tub4
          rw [coord_beq_false (a := y + 4) (b := x - 4) (c := 4) (d := 3) (by omega),
            coord_beq_false (a := y + 4) (b := x - 4) (c := 5) (d := 4) (by omega),
            coord_beq_false (a := x) (b := y) (c := 4) (d := 3) (by omega),
            coord_beq_false (a := x) (b := y) (c := 5) (d := 4) (by omega),
            coord_beq_false (a := x) (b := y) (c := 3) (d := 4) (by omega),
            coord_beq_false (a := x) (b := y) (c := 4) (d := 5) (by omega)]
          rfl
        · rw [hch x y (by omega) (by omega) hu]
          unfold tub4
          rw [coord_beq_false (a := x) (b := y) (c := 3) (d := 4) (by omega),
            coord_beq_false (a := x) (b := y) (c := 4) (d := 5) (by omega)]
          simp

/-- 孤立 Tub `tub4` 的单步不动点性（仅用于通道深处 `x + y ≥ 3` 的直接计算）。 -/
private theorem step_tub4_in_strip (x y : Int)
    (hd1 : 1 ≤ x - y) (hd2 : x - y ≤ 3) (hu : 3 ≤ x + y) :
    step tub4 (x, y) = ((x, y) == (4, 3) || (x, y) == (5, 4)) := by
  by_cases hfar : x < 2 ∨ x > 6 ∨ y < 2 ∨ y > 5
  · have hzero : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        tub4 (coordAdd (x, y) (dx, dy)) = false := by
      intro dx dy hx1 hx2 hy1 hy2
      unfold tub4 coordAdd
      rw [coord_beq_false (by omega), coord_beq_false (by omega),
        coord_beq_false (by omega), coord_beq_false (by omega)]
      rfl
    rw [step_uniform_neighborhood tub4 (x, y) false hzero]
    rw [coord_beq_false (by omega), coord_beq_false (by omega)]
    rfl
  · have hx : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
    have hy : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    first | omega | rfl

/-- **核心单步不变性定理**：`B3/S23` 演化严格保持 45° 对角通道 `H = 3` 的静态 Tub 大坝 `DiagH3Inv`！ -/
theorem step_preserves_diagH3Inv {g : Grid} (h : DiagH3Inv g) :
    DiagH3Inv (step g) := by
  rcases h with ⟨hper, hmir, hgut0, hgut4, hch⟩
  have hfull : DiagH3Inv g := ⟨hper, hmir, hgut0, hgut4, hch⟩
  refine ⟨step_preserves_diagPeriodic8 hper, step_preserves_diagMirror0 hmir, ?_, ?_, ?_⟩
  · -- 沟槽 x - y = 0 保持全死（6 个非沟槽邻居成 3 对镜像相等，总和为偶数 ≠ 3）
    intro x y hxy
    have hyx : y = x := by omega
    subst y
    have hc0 : g (x, x) = false := hgut0 x x (by omega)
    have h1 : g (x + -1, x + -1) = false := hgut0 (x + -1) (x + -1) (by omega)
    have h8 : g (x + 1, x + 1) = false := hgut0 (x + 1) (x + 1) (by omega)
    have p1 : g (x + 0, x + -1) = g (x + -1, x + 0) := hmir (x + -1) (x + 0)
    have p2 : g (x + 1, x + -1) = g (x + -1, x + 1) := hmir (x + -1) (x + 1)
    have p3 : g (x + 1, x + 0) = g (x + 0, x + 1) := hmir (x + 0) (x + 1)
    simp only [step, liveNeighbors, coordAdd, hc0, h1, h8, p1, p2, p3]
    cases g (x + -1, x + 0) <;> cases g (x + -1, x + 1) <;> cases g (x + 0, x + 1) <;> rfl
  · -- 沟槽 x - y = 4 保持全死（关于 x - y = 4 的镜像使 6 个非沟槽邻居成 3 对相等）
    intro x y hxy
    have hx_eq : x = y + 4 := by omega
    subst x
    have hc0 : g (y + 4, y) = false := hgut4 (y + 4) y (by omega)
    have h1 : g (y + 4 + -1, y + -1) = false := hgut4 (y + 4 + -1) (y + -1) (by omega)
    have h8 : g (y + 4 + 1, y + 1) = false := hgut4 (y + 4 + 1) (y + 1) (by omega)
    have mir4 : ∀ dx dy : Int, g (y + 4 + dy, y + dx) = g (y + 4 + dx, y + dy) := by
      intro dx dy
      have h' := diag_mirror4_of_inv hper hmir (y + 4 + dx) (y + dy)
      have heq : (y + dy + 4, y + 4 + dx - 4) = (y + 4 + dy, y + dx) := by
        apply Prod.ext <;> omega
      rwa [heq] at h'
    have p1 : g (y + 4 + 0, y + -1) = g (y + 4 + -1, y + 0) := mir4 (-1) 0
    have p2 : g (y + 4 + 1, y + -1) = g (y + 4 + -1, y + 1) := mir4 (-1) 1
    have p3 : g (y + 4 + 1, y + 0) = g (y + 4 + 0, y + 1) := mir4 0 1
    simp only [step, liveNeighbors, coordAdd, hc0, h1, h8, p1, p2, p3]
    cases g (y + 4 + -1, y + 0) <;> cases g (y + 4 + -1, y + 1) <;>
      cases g (y + 4 + 0, y + 1) <;> rfl
  · -- 通道后半段 1 ≤ x - y ≤ 3 ∧ 1 ≤ x + y
    intro x y hd1 hd2 hu
    by_cases hu1 : x + y = 1
    · -- 仅有两点 (1, 0) 与 (2, -1)，各自至多只有 2 个活邻居来自 x + y ≤ 0，绝不可能诞生！
      have hxy : (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = -1) := by omega
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h00 : g (0, 0) = false := hgut0 0 0 (by omega)
        have h11 : g (1, 1) = false := hgut0 1 1 (by omega)
        have h01 : g (0, 1) = false := diagH3Inv_band_eq_tub4 hfull 0 1 (by omega) (by omega) (by omega)
        have h10 : g (1, 0) = false := diagH3Inv_band_eq_tub4 hfull 1 0 (by omega) (by omega) (by omega)
        have h2m1 : g (2, -1) = false := diagH3Inv_band_eq_tub4 hfull 2 (-1) (by omega) (by omega) (by omega)
        have h20 : g (2, 0) = false := diagH3Inv_band_eq_tub4 hfull 2 0 (by omega) (by omega) (by omega)
        have h21 : g (2, 1) = false := diagH3Inv_band_eq_tub4 hfull 2 1 (by omega) (by omega) (by omega)
        change lifeRule (g (1, 0))
          (boolToNat (g (0, -1)) + boolToNat (g (0, 0)) + boolToNat (g (0, 1)) +
           boolToNat (g (1, -1)) + boolToNat (g (1, 1)) +
           boolToNat (g (2, -1)) + boolToNat (g (2, 0)) + boolToNat (g (2, 1))) = false
        rw [h00, h11, h01, h10, h2m1, h20, h21]
        cases g (0, -1) <;> cases g (1, -1) <;> rfl
      · have h2m2 : g (2, -2) = false := hgut4 2 (-2) (by omega)
        have h3m1 : g (3, -1) = false := hgut4 3 (-1) (by omega)
        have h10 : g (1, 0) = false := diagH3Inv_band_eq_tub4 hfull 1 0 (by omega) (by omega) (by omega)
        have h2m1 : g (2, -1) = false := diagH3Inv_band_eq_tub4 hfull 2 (-1) (by omega) (by omega) (by omega)
        have h20 : g (2, 0) = false := diagH3Inv_band_eq_tub4 hfull 2 0 (by omega) (by omega) (by omega)
        have h30 : g (3, 0) = false := diagH3Inv_band_eq_tub4 hfull 3 0 (by omega) (by omega) (by omega)
        have h3m2 : g (3, -2) = false := diagH3Inv_band_eq_tub4 hfull 3 (-2) (by omega) (by omega) (by omega)
        change lifeRule (g (2, -1))
          (boolToNat (g (1, -2)) + boolToNat (g (1, -1)) + boolToNat (g (1, 0)) +
           boolToNat (g (2, -2)) + boolToNat (g (2, 0)) +
           boolToNat (g (3, -2)) + boolToNat (g (3, -1)) + boolToNat (g (3, 0))) = false
        rw [h2m2, h3m1, h10, h2m1, h20, h30, h3m2]
        cases g (1, -2) <;> cases g (1, -1) <;> rfl
    · by_cases hu2 : x + y = 2
      · -- 仅有单点 (2, 0)，至多只有 1 个活邻居 (1, -1)
        have hx : x = 2 := by omega
        have hy : y = 0 := by omega
        subst x; subst y
        have h10 : g (1, 0) = false := diagH3Inv_band_eq_tub4 hfull 1 0 (by omega) (by omega) (by omega)
        have h11 : g (1, 1) = false := hgut0 1 1 (by omega)
        have h2m1 : g (2, -1) = false := diagH3Inv_band_eq_tub4 hfull 2 (-1) (by omega) (by omega) (by omega)
        have h20 : g (2, 0) = false := diagH3Inv_band_eq_tub4 hfull 2 0 (by omega) (by omega) (by omega)
        have h21 : g (2, 1) = false := diagH3Inv_band_eq_tub4 hfull 2 1 (by omega) (by omega) (by omega)
        have h3m1 : g (3, -1) = false := hgut4 3 (-1) (by omega)
        have h30 : g (3, 0) = false := diagH3Inv_band_eq_tub4 hfull 3 0 (by omega) (by omega) (by omega)
        have h31 : g (3, 1) = false := diagH3Inv_band_eq_tub4 hfull 3 1 (by omega) (by omega) (by omega)
        change lifeRule (g (2, 0))
          (boolToNat (g (1, -1)) + boolToNat (g (1, 0)) + boolToNat (g (1, 1)) +
           boolToNat (g (2, -1)) + boolToNat (g (2, 1)) +
           boolToNat (g (3, -1)) + boolToNat (g (3, 0)) + boolToNat (g (3, 1))) = false
        rw [h10, h11, h2m1, h20, h21, h3m1, h30, h31]
        cases g (1, -1) <;> rfl
      · -- 深处 x + y ≥ 3：全部 3×3 邻居落入 `-1 ≤ d' ≤ 5 ∧ 1 ≤ u'`，完全等同于孤立 Tub！
        have hloc : ∀ δ : Coord, InBox 1 δ → g (coordAdd (x, y) δ) = tub4 (coordAdd (x, y) δ) := by
          intro δ hδ
          rcases δ with ⟨dx, dy⟩
          rcases hδ with ⟨a, b, c1, d⟩
          exact diagH3Inv_band_eq_tub4 hfull (x + dx) (y + dy) (by omega) (by omega) (by omega)
        rw [step_local_agree hloc]
        exact step_tub4_in_strip x y hd1 hd2 (by omega)

theorem evolve_preserves_diagH3Inv {g : Grid} (h : DiagH3Inv g) (t : Nat) :
    DiagH3Inv (evolve g t) := by
  induction t with
  | zero => exact h
  | succ k ih => exact step_preserves_diagH3Inv ih

/-- 将任意坐标按对角周期 `(4, -4)` 与偶镜像折叠到基本带 `0 ≤ x - y ≤ 4`（保持 `x + y` 不变）。 -/
private def diagFold (p : Coord) : Coord :=
  let d : Int := p.1 - p.2
  let q : Int := d / 8
  let r : Int := d % 8
  if r ≤ 4 then (p.1 - 4 * q, p.2 + 4 * q)
  else (p.2 + 4 * q + 4, p.1 - 4 * q - 4)

/-- 基本带 `0 ≤ x - y ≤ 4` 上的初始格局：前半带嵌入平移后的有限种子，后半带置入 Tub 大坝。 -/
private def diagHalfWall (seed : FiniteSeed) (sx sy : Int) (p : Coord) : Bool :=
  if p.1 - p.2 = 0 ∨ p.1 - p.2 = 4 then false
  else if p.1 + p.2 ≤ 0 then seed.state (p.1 - sx, p.2 - sy)
  else (p == (4, 3) || p == (5, 4))

private def diagWallGrid (seed : FiniteSeed) (sx sy : Int) : Grid :=
  fun p => diagHalfWall seed sx sy (diagFold p)

private theorem diagFold_in_fundamental (x y : Int) (h1 : 0 ≤ x - y) (h2 : x - y ≤ 4) :
    diagFold (x, y) = (x, y) := by
  have hq : (x - y) / 8 = 0 := Int.ediv_eq_zero_of_lt h1 (by omega)
  have hr : (x - y) % 8 = x - y := Int.emod_eq_of_lt h1 (by omega)
  simp only [diagFold, hq, hr, h2, ↓reduceIte]
  apply Prod.ext <;> omega

private theorem diagFold_periodic8 (x y : Int) :
    diagFold (x + 4, y - 4) = diagFold (x, y) := by
  have hd : (x + 4) - (y - 4) = (x - y) + 8 := by omega
  have hq : ((x - y) + 8) / 8 = (x - y) / 8 + 1 := by omega
  have hr : ((x - y) + 8) % 8 = (x - y) % 8 := by omega
  simp only [diagFold, hd, hq, hr]
  split
  · apply Prod.ext <;> omega
  · apply Prod.ext <;> omega

private theorem diagWallGrid_mirror0 (seed : FiniteSeed) (sx sy x y : Int) :
    diagWallGrid seed sx sy (y, x) = diagWallGrid seed sx sy (x, y) := by
  let d : Int := x - y
  let q : Int := d / 8
  let r : Int := d % 8
  have hdiv : 8 * q + r = d := Int.mul_ediv_add_emod d 8
  have hr0 : 0 ≤ r := Int.emod_nonneg d (by omega)
  have hr8 : r < 8 := Int.emod_lt_of_pos d (by omega)
  by_cases h0 : r = 0
  · have hq' : (y - x) / 8 = -q := by omega
    have hr' : (y - x) % 8 = 0 := by omega
    simp only [diagWallGrid, diagFold, show x - y = d from rfl,
      show d / 8 = q from rfl, show d % 8 = r from rfl, h0, hq', hr', diagHalfWall]
    have hdiff1 : (y - 4 * -q) - (x + 4 * -q) = 0 := by omega
    have hdiff2 : (x - 4 * q) - (y + 4 * q) = 0 := by omega
    simp [hdiff1, hdiff2]
  · by_cases h4 : r = 4
    · have hq' : (y - x) / 8 = -q - 1 := by omega
      have hr' : (y - x) % 8 = 4 := by omega
      simp only [diagWallGrid, diagFold, show x - y = d from rfl,
        show d / 8 = q from rfl, show d % 8 = r from rfl, h4, hq', hr', diagHalfWall]
      have hdiff1 : (y - 4 * (-q - 1)) - (x + 4 * (-q - 1)) = 4 := by omega
      have hdiff2 : (x - 4 * q) - (y + 4 * q) = 4 := by omega
      simp [hdiff1, hdiff2]
    · by_cases hle : r ≤ 4
      · have hq' : (y - x) / 8 = -q - 1 := by omega
        have hr' : (y - x) % 8 = 8 - r := by omega
        have hgt' : ¬ (8 - r ≤ 4) := by omega
        have hfold : diagFold (y, x) = diagFold (x, y) := by
          simp only [diagFold, show x - y = d from rfl,
            show d / 8 = q from rfl, show d % 8 = r from rfl, hq', hr', hle, hgt', ↓reduceIte]
          apply Prod.ext <;> omega
        simp only [diagWallGrid, hfold]
      · have hq' : (y - x) / 8 = -q - 1 := by omega
        have hr' : (y - x) % 8 = 8 - r := by omega
        have hle' : 8 - r ≤ 4 := by omega
        have hfold : diagFold (y, x) = diagFold (x, y) := by
          simp only [diagFold, show x - y = d from rfl,
            show d / 8 = q from rfl, show d % 8 = r from rfl, hq', hr', hle, hle', ↓reduceIte]
          apply Prod.ext <;> omega
        simp only [diagWallGrid, hfold]

/-- **定理 5C（45° 主对角带宽 ≤ 3 无黑洞模式定理）**：
    在标准 B3/S23 生命游戏中，**不存在任何**对角带宽 ≤ 3（即存在整数 `d₀` 使全部域点满足
    `d₀ ≤ p.1 - p.2 ≤ d₀ + 2`，沿对角方向长度任意大！）的对抗性黑洞模式。 -/
theorem no_diagMinus3_blackHole_pattern (seed : FiniteSeed)
    (hdiag : ∃ d₀ : Int, ∀ p ∈ seed.domain, d₀ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₀ + 2) :
    ¬ IsBlackHolePattern seed := by
  intro hbh
  rcases hdiag with ⟨d₀, hd₀⟩
  rcases exists_box_bound seed.domain with ⟨R, hR⟩
  let sy : Int := -((R : Int) + (1 - d₀).natAbs + 1)
  let sx : Int := sy + (1 - d₀)
  let g : Grid := diagWallGrid seed sx sy
  have hinv : DiagH3Inv g := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y; simp only [g, diagWallGrid, diagFold_periodic8]
    · intro x y; exact diagWallGrid_mirror0 seed sx sy x y
    · intro x y h0
      simp only [g, diagWallGrid, diagFold_in_fundamental x y (by omega) (by omega), diagHalfWall, h0,
        true_or, ↓reduceIte]
    · intro x y h4
      simp only [g, diagWallGrid, diagFold_in_fundamental x y (by omega) (by omega), diagHalfWall, h4,
        or_true, ↓reduceIte]
    · intro x y h1 h3 hu
      simp only [g, diagWallGrid, diagFold_in_fundamental x y (by omega) (by omega), diagHalfWall]
      have hne04 : ¬ (x - y = 0 ∨ x - y = 4) := by omega
      have hnpos : ¬ (x + y ≤ 0) := by omega
      simp only [hne04, hnpos, ↓reduceIte]
  let c : Grid := translate (sx, sy) g
  have hc : MatchesSeed seed c := by
    intro p hp
    rcases p with ⟨px, py⟩
    have hbox := hR (px, py) hp
    have hd := hd₀ (px, py) hp
    have hdiff1 : 1 ≤ (px + sx) - (py + sy) := by dsimp only [sx, sy]; omega
    have hdiff3 : (px + sx) - (py + sy) ≤ 3 := by dsimp only [sx, sy]; omega
    have hsum : (px + sx) + (py + sy) ≤ 0 := by
      rcases hbox with ⟨_, hx2, _, hy2⟩
      dsimp only [sx, sy]
      omega
    simp only [c, translate, coordAdd, g, diagWallGrid,
      diagFold_in_fundamental (px + sx) (py + sy) (by omega) (by omega), diagHalfWall]
    have hne04 : ¬ ((px + sx) - (py + sy) = 0 ∨ (px + sx) - (py + sy) = 4) := by omega
    simp only [hne04, hsum, ↓reduceIte]
    congr 1
    apply Prod.ext <;> omega
  let target : Coord := (4 - sx, 3 - sy)
  rcases hbh c hc target with ⟨S, hS⟩
  have hfalse : evolve c S target = false := hS S (Nat.le_refl S)
  have htrans : evolve c S target = evolve g S (4, 3) := by
    rw [evolve_translate (sx, sy) g S target]
    congr 1
    apply Prod.ext <;> dsimp only [coordAdd, target] <;> omega
  have htrue : evolve g S (4, 3) = true := by
    have h := (evolve_preserves_diagH3Inv hinv S).2.2.2.2 4 3 (by omega) (by omega) (by omega)
    exact h
  rw [htrans, htrue] at hfalse
  cases hfalse

/-- **定理 5D（45° 反对角带宽 ≤ 3 无黑洞模式定理）**：
    由 D₄ 90° 旋转等变性，标准 B3/S23 中也不存在任何反对角带宽 ≤ 3
    （`u₀ ≤ p.1 + p.2 ≤ u₀ + 2`，沿反对角方向长度任意大）的对抗性黑洞模式。 -/
theorem no_diagPlus3_blackHole_pattern (seed : FiniteSeed)
    (hanti : ∃ u₀ : Int, ∀ p ∈ seed.domain, u₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u₀ + 2) :
    ¬ IsBlackHolePattern seed := by
  intro hbh
  rcases hanti with ⟨u₀, hu₀⟩
  let rotSeed : FiniteSeed :=
    { domain := seed.domain.map D4.rot270.apply
      state  := fun q => seed.state (D4.rot90.apply q) }
  have hrot_diag : ∃ d₀ : Int, ∀ q ∈ rotSeed.domain, d₀ ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ d₀ + 2 := by
    refine ⟨u₀, ?_⟩
    intro q hq
    simp only [rotSeed, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases p with ⟨px, py⟩
    have := hu₀ (px, py) hp
    dsimp only [D4.apply]
    omega
  apply no_diagMinus3_blackHole_pattern rotSeed hrot_diag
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
  intro y
  rcases hbh c' hc' (D4.rot90.apply y) with ⟨S, hS⟩
  refine ⟨S, fun t ht => ?_⟩
  have h := hS t ht
  rw [evolve_d4_equivariant D4.rot270 c t (D4.rot90.apply y)] at h
  have hinv : D4.rot270.apply (D4.rot90.apply y) = y := D4.apply_inv_right D4.rot270 y
  rwa [hinv] at h

end IceNineLife
