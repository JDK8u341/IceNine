/-
  IceNineLife/SmallPClusterExpansion.lean

  小密度 `p → 0` 随机汤极限的 `|L| ≤ 4` 真空有限团簇完备演化分类与 `|L| = 5` 锐度定理
  （100% 纯核心 Lean 4 内核 `rfl` + SWAR 16×16 位板验证，零外部信任）：

  1. **通用 `|L| ≤ 2` 单步灭绝定理**（`atMost2_dies_step1`）：
     全平面 `ℤ²` 上任意至多 2 个活细胞的有限构型，经 1 步演化必彻底清零。
  2. **通用 `|L| ≤ 3` 终极周期-2 与灰烬分类定理**（`atMost3_eventually_period2` / `atMost3_settle_and_ash_at`）：
     全平面 `ℤ²` 上任意至多 3 个活细胞的有限构型（零空间盒限制、零连通性假设），
     必在至多 `t = 2` 步后进入周期-2 稳态（`evolve G 4 = evolve G 2`），
     且终态严格限于 `{∅, Block, Blinker}`。
  3. **通用 `|L| ≤ 4` 终极周期-2 与 10 种标准灰烬完备分类主定理**
     （`every_atMost4_settle_and_ash` / `every_atMost4_eventually_period2` /
      `every_atMost4_period2_ge11` / `every_atMost4_exact_ash_classification`）：
     全平面 `ℤ²` 上**任意**至多 4 个活细胞的有限构型（无论间距多远、是否连通、无任何对称性），
     必在至多 `t = 11` 步后永久锁死为周期-2 稳态（`∀ t ≥ 11, evolve G (t + 2) = evolve G t`），
     且 `evolve G 11` 精确平移等价于仅有的 10 种标准灰烬之一：
     `Empty`、`Block`、`Blinker (V/H)`、`Tub`、`Beehive (V/H)`、`Pond`、`TrafficLight (A/B)`。
     推论：不存在任何 `≤ 4` 活细胞的滑翔机、飞船、逃逸波或周期 `≥ 3` 振荡子！
  4. **精确 `|L| = 5` 锐度定理**（`glider5_escapes_sharp`）：
     5-细胞滑翔机（Glider）每 4 步净平移 `(1, 1)`，永不进入周期-2 稳态且向无穷远逃逸，
     证明阈值 `|L| ≤ 4` 绝对精确不可提升。
-/

import IceNineLife.SwarBitboard

namespace IceNineLife

/-! ## 一、有限支集列表格局、`D₄` 对称不变性与 `|L| ≤ 2` 隔离消去引理 -/

/-- 由有限活细胞坐标列表构造全平面格局（`p` 存活当且仅当 `p ∈ L`）。 -/
def gridOfCoords (L : List Coord) : Grid :=
  fun p => decide (p ∈ L)

/-- 全平面空格局。 -/
def vacuumGrid : Grid := fun _ => false

theorem gridOfCoords_congr {A B : List Coord} (h : ∀ p : Coord, p ∈ A ↔ p ∈ B) :
    gridOfCoords A = gridOfCoords B := by
  funext p; unfold gridOfCoords; simp [h p]

/-- 8-元二面体群 `D₄` 在 `ℤ²` 上的作用。 -/
inductive Sym8 where
  | id | rot90 | rot180 | rot270 | flipX | flipY | flipDiag | flipAntiDiag

def sym8Apply (s : Sym8) (p : Coord) : Coord :=
  match s with
  | .id           => (p.1, p.2)
  | .rot90        => (-p.2, p.1)
  | .rot180       => (-p.1, -p.2)
  | .rot270       => (p.2, -p.1)
  | .flipX        => (-p.1, p.2)
  | .flipY        => (p.1, -p.2)
  | .flipDiag     => (p.2, p.1)
  | .flipAntiDiag => (-p.2, -p.1)

def sym8Inv (s : Sym8) : Sym8 :=
  match s with
  | .rot90  => .rot270
  | .rot270 => .rot90
  | s       => s

theorem sym8Apply_inv_left (s : Sym8) (p : Coord) : sym8Apply (sym8Inv s) (sym8Apply s p) = p := by
  cases s <;> cases p <;> simp [sym8Apply, sym8Inv]

theorem sym8Apply_inv_right (s : Sym8) (p : Coord) : sym8Apply s (sym8Apply (sym8Inv s) p) = p := by
  cases s <;> cases p <;> simp [sym8Apply, sym8Inv]

theorem sym8Apply_zero (s : Sym8) : sym8Apply s (0, 0) = (0, 0) := by
  cases s <;> rfl

private theorem step_pull_flipX (g : Grid) (p : Coord) :
    step (fun q => g (-q.1, q.2)) p = step g (-p.1, p.2) := by
  rcases p with ⟨x, y⟩
  unfold step liveNeighbors coordAdd; dsimp only
  have hm : -(x + -1) = -x + 1 := by omega
  have h0 : -(x + 0) = -x + 0 := by omega
  have hp : -(x + 1) = -x + -1 := by omega
  rw [hm, h0, hp]
  congr 1; omega

private theorem step_pull_flipY (g : Grid) (p : Coord) :
    step (fun q => g (q.1, -q.2)) p = step g (p.1, -p.2) := by
  rcases p with ⟨x, y⟩
  unfold step liveNeighbors coordAdd; dsimp only
  have hm : -(y + -1) = -y + 1 := by omega
  have h0 : -(y + 0) = -y + 0 := by omega
  have hp : -(y + 1) = -y + -1 := by omega
  rw [hm, h0, hp]
  congr 1; omega

private theorem step_pull_swapXY (g : Grid) (p : Coord) :
    step (fun q => g (q.2, q.1)) p = step g (p.2, p.1) := by
  rcases p with ⟨x, y⟩
  unfold step liveNeighbors coordAdd; dsimp only
  congr 1; omega

theorem step_sym8 (s : Sym8) (g : Grid) (p : Coord) :
    step (fun q => g (sym8Apply s q)) p = step g (sym8Apply s p) := by
  cases s with
  | id => rfl
  | flipX => exact step_pull_flipX g p
  | flipY => exact step_pull_flipY g p
  | flipDiag => exact step_pull_swapXY g p
  | rot180 =>
    have h1 := step_pull_flipY (fun q => g (-q.1, q.2)) p
    have h2 := step_pull_flipX g (p.1, -p.2)
    simpa [sym8Apply] using h1.trans h2
  | rot90 =>
    have h1 := step_pull_swapXY (fun q => g (-q.1, q.2)) p
    have h2 := step_pull_flipX g (p.2, p.1)
    simpa [sym8Apply] using h1.trans h2
  | rot270 =>
    have h1 := step_pull_swapXY (fun q => g (q.1, -q.2)) p
    have h2 := step_pull_flipY g (p.2, p.1)
    simpa [sym8Apply] using h1.trans h2
  | flipAntiDiag =>
    have h1 := step_pull_swapXY (fun q => g (-q.1, -q.2)) p
    have h2 := step_pull_flipY (fun q => g (-q.1, q.2)) (p.2, p.1)
    have h3 := step_pull_flipX g (p.2, -p.1)
    simpa [sym8Apply] using h1.trans (h2.trans h3)

theorem evolve_sym8 (s : Sym8) (g : Grid) :
    ∀ (t : Nat) (p : Coord), evolve (fun q => g (sym8Apply s q)) t p = evolve g t (sym8Apply s p)
  | 0, _ => rfl
  | t + 1, p => by
    change step (evolve (fun q => g (sym8Apply s q)) t) p = step (evolve g t) (sym8Apply s p)
    have ih : evolve (fun q => g (sym8Apply s q)) t = fun q => evolve g t (sym8Apply s q) :=
      funext (evolve_sym8 s g t)
    rw [ih]
    exact step_sym8 s (evolve g t) p

private theorem evolve_add_sp (g : Grid) (a : Nat) : ∀ b : Nat, evolve (evolve g a) b = evolve g (a + b)
  | 0 => rfl
  | b + 1 => by
    change step (evolve (evolve g a) b) = step (evolve g (a + b))
    rw [evolve_add_sp g a b]

theorem sym8Apply_coordAdd (s : Sym8) (p q : Coord) :
    sym8Apply s (coordAdd p q) = coordAdd (sym8Apply s p) (sym8Apply s q) := by
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  cases s <;> dsimp only [sym8Apply, coordAdd] <;> apply Prod.ext <;> omega

theorem coordSub_add_cancel (p q : Coord) : coordSub (coordAdd p q) q = p := by
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  dsimp only [coordSub, coordAdd]; apply Prod.ext <;> omega

theorem gridOfCoords_translate_sym8 (v : Coord) (s : Sym8) (L : List Coord) :
    (fun q => gridOfCoords L (coordAdd (sym8Apply (sym8Inv s) q) v)) =
    gridOfCoords (L.map (fun p => sym8Apply s (coordSub p v))) := by
  funext q
  unfold gridOfCoords
  apply decide_eq_decide.mpr
  simp only [List.mem_map]
  constructor
  · intro hm
    refine ⟨coordAdd (sym8Apply (sym8Inv s) q) v, hm, ?_⟩
    rw [coordSub_add_cancel, sym8Apply_inv_right]
  · rintro ⟨p, hp, hq⟩
    have h1 : coordSub p v = sym8Apply (sym8Inv s) q := by
      have := congrArg (sym8Apply (sym8Inv s)) hq
      simpa [sym8Apply_inv_left] using this
    have h2 : p = coordAdd (sym8Apply (sym8Inv s) q) v := by
      generalize hr : sym8Apply (sym8Inv s) q = r at h1 ⊢
      rcases p with ⟨px, py⟩; rcases v with ⟨vx, vy⟩; rcases r with ⟨rx, ry⟩
      simp only [coordSub, coordAdd, Prod.mk.injEq] at h1 ⊢; exact ⟨by omega, by omega⟩
    exact h2 ▸ hp

/-- 任意位于 `[-2, 2]² \ {(0,0)}` 的非零格点，必可在某个 `D₄` 对称变换下映入 5-点基本楔区。 -/
theorem exists_sym8_wedge (p : Coord)
    (hx1 : -2 ≤ p.1) (hx2 : p.1 ≤ 2) (hy1 : -2 ≤ p.2) (hy2 : p.2 ≤ 2) (hne : p ≠ (0, 0)) :
    ∃ s : Sym8, sym8Apply s p ∈ ([(1, 0), (1, 1), (2, 0), (2, 1), (2, 2)] : List Coord) := by
  rcases p with ⟨x, y⟩
  have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact ⟨.rot180, by decide⟩
  · exact ⟨.rot180, by decide⟩
  · exact ⟨.flipX, by decide⟩
  · exact ⟨.flipX, by decide⟩
  · exact ⟨.flipX, by decide⟩
  · exact ⟨.flipAntiDiag, by decide⟩
  · exact ⟨.rot180, by decide⟩
  · exact ⟨.flipX, by decide⟩
  · exact ⟨.flipX, by decide⟩
  · exact ⟨.rot270, by decide⟩
  · exact ⟨.rot90, by decide⟩
  · exact ⟨.rot90, by decide⟩
  · exact absurd rfl hne
  · exact ⟨.flipDiag, by decide⟩
  · exact ⟨.flipDiag, by decide⟩
  · exact ⟨.rot90, by decide⟩
  · exact ⟨.flipY, by decide⟩
  · exact ⟨.id, by decide⟩
  · exact ⟨.id, by decide⟩
  · exact ⟨.flipDiag, by decide⟩
  · exact ⟨.flipY, by decide⟩
  · exact ⟨.flipY, by decide⟩
  · exact ⟨.id, by decide⟩
  · exact ⟨.id, by decide⟩
  · exact ⟨.id, by decide⟩

/-- 两个格点满足 `L_∞` 距离 `≤ 2`（即处于彼此的 `5×5` 邻域内）。 -/
def Adj2 (p q : Coord) : Prop :=
  -2 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 2 ∧ -2 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 2

instance : DecidableRel Adj2 := fun p q => by
  unfold Adj2; infer_instance

theorem adj2_symm {p q : Coord} (h : Adj2 p q) : Adj2 q p := by
  unfold Adj2 at *; omega

theorem adj2_translate_sym8 (v : Coord) (s : Sym8) {p q : Coord} (h : Adj2 p q) :
    Adj2 (sym8Apply s (coordSub p v)) (sym8Apply s (coordSub q v)) := by
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩; rcases v with ⟨vx, vy⟩
  unfold Adj2 coordSub at *
  cases s <;> simp only [sym8Apply] <;> omega

private def PairwiseNe : List Coord → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ PairwiseNe xs

private def sumNatList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

private theorem sum_eq_le_one (t : Coord) :
    ∀ (xs : List Coord), PairwiseNe xs →
      sumNatList (xs.map (fun p => boolToNat (decide (p = t)))) ≤ 1
  | [], _ => Nat.zero_le 1
  | hd :: tl, ⟨hnot, htl⟩ => by
    simp only [List.map_cons, sumNatList]
    by_cases hdt : hd = t
    · subst hdt
      have hzero : ∀ (us : List Coord), (∀ u ∈ us, hd ≠ u) →
          sumNatList (us.map (fun p => boolToNat (decide (p = hd)))) = 0 := by
        intro us
        induction us with
        | nil => intro _; rfl
        | cons u us' ihu =>
          intro hall
          have hne : u ≠ hd := Ne.symm (hall u (List.Mem.head _))
          simp only [List.map_cons, sumNatList]
          rw [decide_eq_false hne]
          change 0 + _ = 0
          rw [Nat.zero_add]
          exact ihu (fun v hv => hall v (List.Mem.tail _ hv))
      rw [hzero tl hnot]; simp [boolToNat]
    · rw [decide_eq_false hdt]
      change 0 + _ ≤ 1
      rw [Nat.zero_add]
      exact sum_eq_le_one t tl htl

private theorem sum_mem2_le (a b : Coord) :
    ∀ (xs : List Coord),
      sumNatList (xs.map (fun p => boolToNat (decide (p ∈ ([a, b] : List Coord))))) ≤
      sumNatList (xs.map (fun p => boolToNat (decide (p = a)))) +
      sumNatList (xs.map (fun p => boolToNat (decide (p = b))))
  | [] => Nat.zero_le 0
  | hd :: tl => by
    simp only [List.map_cons, sumNatList]
    have h1 : boolToNat (decide (hd ∈ ([a, b] : List Coord))) ≤
        boolToNat (decide (hd = a)) + boolToNat (decide (hd = b)) := by
      by_cases ha : hd = a <;> by_cases hb : hd = b <;> simp [ha, hb, boolToNat]
    have h2 := sum_mem2_le a b tl
    omega

private theorem pairwiseNe_9 (x y : Int) :
    PairwiseNe ([(x + -1, y + -1), (x + 0, y + -1), (x + 1, y + -1),
                 (x + -1, y + 0), (x + 1, y + 0),
                 (x + -1, y + 1), (x + 0, y + 1), (x + 1, y + 1), (x, y)] : List Coord) := by
  simp only [PairwiseNe, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat (first | exact True.intro | constructor | (intro h; simp only [Prod.mk.injEq] at h; omega))

private theorem lifeRule_false_of_le1 (c : Bool) {n : Nat} (hn : n ≤ 1) : lifeRule c n = false := by
  cases c <;> unfold lifeRule <;>
  cases h3 : (n == 3) <;> cases h2 : (n == 2) <;>
  simp_all [beq_iff_eq] <;> omega

private theorem lifeRule_false_of_false_le2 {n : Nat} (hn : n ≤ 2) : lifeRule false n = false := by
  unfold lifeRule
  cases h3 : (n == 3) <;> simp_all [beq_iff_eq] <;> omega

/-- **主定理 1（`|L| ≤ 2` 单步彻底灭绝）**：全平面 `ℤ²` 上任意至多 2 个活细胞的有限构型，
    经 1 步演化必彻底清零。 -/
theorem atMost2_dies_step1 (L : List Coord) (hlen : L.length ≤ 2) :
    step (gridOfCoords L) = vacuumGrid := by
  funext ⟨x, y⟩
  unfold vacuumGrid step liveNeighbors coordAdd gridOfCoords
  dsimp only
  match L with
  | [] => rfl
  | [a] =>
    have hc := sum_eq_le_one a _ (pairwiseNe_9 x y)
    simp only [List.map_cons, List.map_nil, sumNatList, Nat.add_zero] at hc
    have hnb :
        boolToNat (decide ((x + -1, y + -1) ∈ ([a] : List Coord))) +
        boolToNat (decide ((x + 0, y + -1) ∈ ([a] : List Coord))) +
        boolToNat (decide ((x + 1, y + -1) ∈ ([a] : List Coord))) +
        boolToNat (decide ((x + -1, y + 0) ∈ ([a] : List Coord))) +
        boolToNat (decide ((x + 1, y + 0) ∈ ([a] : List Coord))) +
        boolToNat (decide ((x + -1, y + 1) ∈ ([a] : List Coord))) +
        boolToNat (decide ((x + 0, y + 1) ∈ ([a] : List Coord))) +
        boolToNat (decide ((x + 1, y + 1) ∈ ([a] : List Coord))) ≤ 1 := by
      simp only [List.mem_singleton]; omega
    exact lifeRule_false_of_le1 _ (by omega)
  | [a, b] =>
    have hle := sum_mem2_le a b
      [(x + -1, y + -1), (x + 0, y + -1), (x + 1, y + -1),
       (x + -1, y + 0), (x + 1, y + 0),
       (x + -1, y + 1), (x + 0, y + 1), (x + 1, y + 1), (x, y)]
    have ha1 := sum_eq_le_one a _ (pairwiseNe_9 x y)
    have hb1 := sum_eq_le_one b _ (pairwiseNe_9 x y)
    simp only [List.map_cons, List.map_nil, sumNatList, Nat.add_zero] at hle ha1 hb1
    have hnb :
        boolToNat (decide ((x + -1, y + -1) ∈ ([a, b] : List Coord))) +
        boolToNat (decide ((x + 0, y + -1) ∈ ([a, b] : List Coord))) +
        boolToNat (decide ((x + 1, y + -1) ∈ ([a, b] : List Coord))) +
        boolToNat (decide ((x + -1, y + 0) ∈ ([a, b] : List Coord))) +
        boolToNat (decide ((x + 1, y + 0) ∈ ([a, b] : List Coord))) +
        boolToNat (decide ((x + -1, y + 1) ∈ ([a, b] : List Coord))) +
        boolToNat (decide ((x + 0, y + 1) ∈ ([a, b] : List Coord))) +
        boolToNat (decide ((x + 1, y + 1) ∈ ([a, b] : List Coord))) +
        boolToNat (decide ((x, y) ∈ ([a, b] : List Coord))) ≤ 2 := by omega
    cases hc : decide ((x, y) ∈ ([a, b] : List Coord))
    · exact lifeRule_false_of_false_le2 (by omega)
    · rw [hc] at hnb
      have hbt : boolToNat true = 1 := rfl
      rw [hbt] at hnb
      exact lifeRule_false_of_le1 true (by omega)
  | _ :: _ :: _ :: _ => simp at hlen

/-- **距离 `L_∞ ≥ 3` 分离消去引理**：若 `B` 与 `A` 在 `L_∞` 距离上均 `≥ 3` 且 `|B| ≤ 2`，
    则单步演化中 `B` 彻底湮灭且对 `A` 零干扰，`step (gridOfCoords (A ++ B)) = step (gridOfCoords A)`。 -/
theorem step_disjoint_Linf3_absorb (A B : List Coord)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ Adj2 a b)
    (hB : B.length ≤ 2) :
    step (gridOfCoords (A ++ B)) = step (gridOfCoords A) := by
  funext p
  by_cases hA : ∃ a ∈ A, -1 ≤ a.1 - p.1 ∧ a.1 - p.1 ≤ 1 ∧ -1 ≤ a.2 - p.2 ∧ a.2 - p.2 ≤ 1
  · rcases hA with ⟨a, haA, hax1, hax2, hay1, hay2⟩
    have hnoB : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        gridOfCoords (A ++ B) (p.1 + dx, p.2 + dy) = gridOfCoords A (p.1 + dx, p.2 + dy) := by
      intro dx dy hx1 hx2 hy1 hy2
      unfold gridOfCoords
      have hnotB : (p.1 + dx, p.2 + dy) ∉ B := by
        intro hmem
        apply hsep a haA (p.1 + dx, p.2 + dy) hmem
        unfold Adj2; omega
      simp [List.mem_append, hnotB]
    have hc0 : gridOfCoords (A ++ B) p = gridOfCoords A p := by
      have h0 := hnoB 0 0 (by omega) (by omega) (by omega) (by omega)
      rcases p with ⟨px, py⟩; simpa using h0
    unfold step liveNeighbors coordAdd; dsimp only
    rw [hnoB (-1) (-1) (by omega) (by omega) (by omega) (by omega),
        hnoB 0 (-1) (by omega) (by omega) (by omega) (by omega),
        hnoB 1 (-1) (by omega) (by omega) (by omega) (by omega),
        hnoB (-1) 0 (by omega) (by omega) (by omega) (by omega),
        hnoB 1 0 (by omega) (by omega) (by omega) (by omega),
        hnoB (-1) 1 (by omega) (by omega) (by omega) (by omega),
        hnoB 0 1 (by omega) (by omega) (by omega) (by omega),
        hnoB 1 1 (by omega) (by omega) (by omega) (by omega),
        hc0]
  · have hnoA : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        (p.1 + dx, p.2 + dy) ∉ A := by
      intro dx dy hx1 hx2 hy1 hy2 hmem
      exact hA ⟨(p.1 + dx, p.2 + dy), hmem, by omega, by omega, by omega, by omega⟩
    have hnoA0 : p ∉ A := by
      have h0 := hnoA 0 0 (by omega) (by omega) (by omega) (by omega)
      rcases p with ⟨px, py⟩; simpa using h0
    have heqB : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        gridOfCoords (A ++ B) (p.1 + dx, p.2 + dy) = gridOfCoords B (p.1 + dx, p.2 + dy) := by
      intro dx dy hx1 hx2 hy1 hy2
      unfold gridOfCoords
      simp [List.mem_append, hnoA dx dy hx1 hx2 hy1 hy2]
    have hcB0 : gridOfCoords (A ++ B) p = gridOfCoords B p := by
      unfold gridOfCoords; simp [List.mem_append, hnoA0]
    have hstepAB : step (gridOfCoords (A ++ B)) p = step (gridOfCoords B) p := by
      unfold step liveNeighbors coordAdd; dsimp only
      rw [heqB (-1) (-1) (by omega) (by omega) (by omega) (by omega),
          heqB 0 (-1) (by omega) (by omega) (by omega) (by omega),
          heqB 1 (-1) (by omega) (by omega) (by omega) (by omega),
          heqB (-1) 0 (by omega) (by omega) (by omega) (by omega),
          heqB 1 0 (by omega) (by omega) (by omega) (by omega),
          heqB (-1) 1 (by omega) (by omega) (by omega) (by omega),
          heqB 0 1 (by omega) (by omega) (by omega) (by omega),
          heqB 1 1 (by omega) (by omega) (by omega) (by omega),
          hcB0]
    have hstepA : step (gridOfCoords A) p = false := by
      unfold step liveNeighbors coordAdd gridOfCoords; dsimp only
      rw [decide_eq_false (hnoA (-1) (-1) (by omega) (by omega) (by omega) (by omega)),
          decide_eq_false (hnoA 0 (-1) (by omega) (by omega) (by omega) (by omega)),
          decide_eq_false (hnoA 1 (-1) (by omega) (by omega) (by omega) (by omega)),
          decide_eq_false (hnoA (-1) 0 (by omega) (by omega) (by omega) (by omega)),
          decide_eq_false (hnoA 1 0 (by omega) (by omega) (by omega) (by omega)),
          decide_eq_false (hnoA (-1) 1 (by omega) (by omega) (by omega) (by omega)),
          decide_eq_false (hnoA 0 1 (by omega) (by omega) (by omega) (by omega)),
          decide_eq_false (hnoA 1 1 (by omega) (by omega) (by omega) (by omega)),
          decide_eq_false hnoA0]
      rfl
    rw [hstepAB, hstepA, atMost2_dies_step1 B hB]; rfl

theorem evolve_vacuumGrid : ∀ t : Nat, evolve vacuumGrid t = vacuumGrid
  | 0 => rfl
  | t + 1 => by
    change step (evolve vacuumGrid t) = vacuumGrid
    rw [evolve_vacuumGrid t]
    funext p; rfl

theorem evolve_period2_of_step {g : Grid} {T : Nat} (h : evolve g (T + 2) = evolve g T) :
    ∀ t ≥ T, evolve g (t + 2) = evolve g t := by
  intro t ht
  have hdiff : t = T + (t - T) := by omega
  rw [hdiff]
  have h1 : evolve g (T + (t - T) + 2) = evolve (evolve g (T + 2)) (t - T) := by
    rw [evolve_add_sp]; congr 1; omega
  have h2 : evolve g (T + (t - T)) = evolve (evolve g T) (t - T) := (evolve_add_sp g T (t - T)).symm
  rw [h1, h2, h]

/-! ## 二、`16×16` SWAR 安全演化器与 10 种标准终态灰烬规范化识别 -/

def spActive : Nat := mkActiveMask 16 16
def spBorder : Nat := mkInnerBorderMask 16 16

private def spAllNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && spAllNat n f

private theorem spAllNat_true : ∀ (n : Nat) (f : Nat → Bool),
    spAllNat n f = true → ∀ k, k < n → f k = true
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, h, k, hk => by
    simp only [spAllNat, Bool.and_eq_true] at h
    by_cases heq : k = n
    · subst heq; exact h.1
    · exact spAllNat_true n f h.2 k (by omega)

private def spAllPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, f => f lo
  | k + 1, lo, f => spAllPow2 k lo f && spAllPow2 k (lo + 2 ^ k) f

private theorem spAllPow2_true : ∀ (k lo : Nat) (f : Nat → Bool),
    spAllPow2 k lo f = true → ∀ x, lo ≤ x → x < lo + 2 ^ k → f x = true
  | 0, lo, f, h, x, h1, h2 => by
    have : x = lo := by omega
    subst this; exact h
  | k + 1, lo, f, h, x, h1, h2 => by
    simp only [spAllPow2, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ k
    · exact spAllPow2_true k lo f h.1 x h1 hlt
    · have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      exact spAllPow2_true k (lo + 2 ^ k) f h.2 x (by omega) (by omega)

private theorem testBit_false_of_lt {n k : Nat} (h : n < 2 ^ k) : n.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; rfl

private def spActiveLit : Nat :=
  0x00007ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe7ffe0000

private def spBorderLit : Nat :=
  0x00007ffe4002400240024002400240024002400240024002400240027ffe0000

private theorem spActive_eq_lit : spActive = spActiveLit := rfl
private theorem spBorder_eq_lit : spBorder = spBorderLit := rfl

private theorem spActive_lt_256 : spActiveLit < 2 ^ 256 := by decide
private theorem spBorder_lt_256 : spBorderLit < 2 ^ 256 := by decide

private theorem spActive_check_256 :
    spAllPow2 8 0 (fun k =>
      spActiveLit.testBit k ==
        (Nat.blt k 256 && Nat.ble 1 (k % 16) && Nat.blt (k % 16 + 1) 16 &&
         Nat.ble 1 (k / 16) && Nat.blt (k / 16 + 1) 16)) = true := rfl

private theorem spBorder_check_256 :
    spAllPow2 8 0 (fun k =>
      spBorderLit.testBit k ==
        (Nat.blt k 256 && Nat.ble 1 (k % 16) && Nat.blt (k % 16 + 1) 16 &&
         Nat.ble 1 (k / 16) && Nat.blt (k / 16 + 1) 16 &&
         (Nat.beq (k % 16) 1 || Nat.beq (k % 16 + 2) 16 ||
          Nat.beq (k / 16) 1 || Nat.beq (k / 16 + 2) 16))) = true := rfl

theorem validSwarMasks_16 : ValidSwarMasks 16 16 spActive spBorder := by
  rw [spActive_eq_lit, spBorder_eq_lit]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · by_cases hk : k < 256
    · have hc := beq_iff_eq.mp (spAllPow2_true 8 0 _ spActive_check_256 k (Nat.zero_le _) hk)
      rw [hc]
      cases h1 : (Nat.blt k 256 && Nat.ble 1 (k % 16) && Nat.blt (k % 16 + 1) 16 &&
                  Nat.ble 1 (k / 16) && Nat.blt (k / 16 + 1) 16)
      · symm; apply decide_eq_false; intro h
        have ht : (Nat.blt k 256 && Nat.ble 1 (k % 16) && Nat.blt (k % 16 + 1) 16 &&
                   Nat.ble 1 (k / 16) && Nat.blt (k / 16 + 1) 16) = true := by
          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; omega
        rw [ht] at h1; cases h1
      · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h1
        symm; apply decide_eq_true; omega
    · have h1 : spActiveLit.testBit k = false :=
        testBit_false_of_lt (Nat.lt_of_lt_of_le spActive_lt_256 (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : decide (k < 16 * 16 ∧ 1 ≤ k % 16 ∧ k % 16 + 1 < 16 ∧ 1 ≤ k / 16 ∧ k / 16 + 1 < 16) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [h1, h2]
  · by_cases hk : k < 256
    · have hc := beq_iff_eq.mp (spAllPow2_true 8 0 _ spBorder_check_256 k (Nat.zero_le _) hk)
      rw [hc]
      cases h1 : (Nat.blt k 256 && Nat.ble 1 (k % 16) && Nat.blt (k % 16 + 1) 16 &&
                  Nat.ble 1 (k / 16) && Nat.blt (k / 16 + 1) 16 &&
                  (Nat.beq (k % 16) 1 || Nat.beq (k % 16 + 2) 16 ||
                   Nat.beq (k / 16) 1 || Nat.beq (k / 16 + 2) 16))
      · symm; apply decide_eq_false; intro h
        have ht : (Nat.blt k 256 && Nat.ble 1 (k % 16) && Nat.blt (k % 16 + 1) 16 &&
                   Nat.ble 1 (k / 16) && Nat.blt (k / 16 + 1) 16 &&
                   (Nat.beq (k % 16) 1 || Nat.beq (k % 16 + 2) 16 ||
                    Nat.beq (k / 16) 1 || Nat.beq (k / 16 + 2) 16)) = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq]
          refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, ?_⟩
          rcases h.2.2.2.2.2 with h' | h' | h' | h'
          · exact Or.inl (Or.inl (Or.inl h'))
          · exact Or.inl (Or.inl (Or.inr h'))
          · exact Or.inl (Or.inr h')
          · exact Or.inr h'
        rw [ht] at h1; cases h1
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h1
        symm; apply decide_eq_true
        refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
        rcases h1.2 with ((h' | h') | h') | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
    · have h1 : spBorderLit.testBit k = false :=
        testBit_false_of_lt (Nat.lt_of_lt_of_le spBorder_lt_256 (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : decide (k < 16 * 16 ∧ 1 ≤ k % 16 ∧ k % 16 + 1 < 16 ∧ 1 ≤ k / 16 ∧ k / 16 + 1 < 16 ∧
          (k % 16 = 1 ∨ k % 16 + 2 = 16 ∨ k / 16 = 1 ∨ k / 16 + 2 = 16)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [h1, h2]

/-- 安全多步 `16×16` SWAR 演化器（中途归零即短路返回 `some 0`）。 -/
def swarIter16 : Nat → Nat → Option Nat
  | 0, b => some b
  | n + 1, b =>
    match swarStepSafe 16 spActive spBorder b with
    | none => none
    | some b' => if b' == 0 then some 0 else swarIter16 n b'

private theorem encodesBox_of_zero {x0 y0 : Int} {G : Grid}
    (he : EncodesBox 16 16 x0 y0 G 0) : G = vacuumGrid := by
  funext ⟨x, y⟩
  by_cases hbox : x0 + 2 ≤ x ∧ x < x0 + 14 ∧ y0 + 2 ≤ y ∧ y < y0 + 14
  · have h1 := he.1 (Int.toNat (x - x0)) (Int.toNat (y - y0)) (by omega) (by omega)
    have hx : x0 + ((Int.toNat (x - x0) : Nat) : Int) = x := by omega
    have hy : y0 + ((Int.toNat (y - y0) : Nat) : Int) = y := by omega
    rw [hx, hy, Nat.zero_testBit] at h1; exact h1
  · exact he.2 (x, y) (by omega)

theorem swarIter16_sound {x0 y0 : Int} :
    ∀ (n : Nat) (G : Grid) (b b' : Nat),
      EncodesBox 16 16 x0 y0 G b →
      swarIter16 n b = some b' →
      EncodesBox 16 16 x0 y0 (evolve G n) b'
  | 0, G, b, b', henc, h => by
    simp only [swarIter16, Option.some.injEq] at h; subst h; exact henc
  | n + 1, G, b, b', henc, h => by
    simp only [swarIter16] at h
    cases hs : swarStepSafe 16 spActive spBorder b with
    | none => rw [hs] at h; cases h
    | some b1 =>
      rw [hs] at h; dsimp only at h
      have henc1 : EncodesBox 16 16 x0 y0 (step G) b1 :=
        swarStepSafe_sound (by omega) (by omega) validSwarMasks_16 henc hs
      cases hz : (b1 == 0) with
      | true =>
        rw [hz] at h; simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        have hb10 : b1 = 0 := beq_iff_eq.mp hz
        subst hb10
        have hstep0 : step G = vacuumGrid := encodesBox_of_zero henc1
        have hev : evolve G (n + 1) = vacuumGrid := by
          have : evolve G (1 + n) = evolve (evolve G 1) n := (evolve_add_sp G 1 n).symm
          have h1n : n + 1 = 1 + n := by omega
          rw [h1n, this]; change evolve (step G) n = vacuumGrid
          rw [hstep0]; exact evolve_vacuumGrid n
        rw [hev]
        exact ⟨fun _ _ _ _ => by simp [vacuumGrid], fun _ _ => rfl⟩
      | false =>
        rw [hz] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hev : evolve G (n + 1) = evolve (step G) n := by
          have : evolve G (1 + n) = evolve (evolve G 1) n := (evolve_add_sp G 1 n).symm
          have h1n : n + 1 = 1 + n := by omega
          rw [h1n, this]; rfl
        rw [hev]
        exact swarIter16_sound n (step G) b1 b' henc1 h

theorem encodesBox_eq_grid {x0 y0 : Int} {G₁ G₂ : Grid} {b : Nat}
    (h1 : EncodesBox 16 16 x0 y0 G₁ b) (h2 : EncodesBox 16 16 x0 y0 G₂ b) : G₁ = G₂ := by
  funext ⟨x, y⟩
  by_cases hbox : x0 + 2 ≤ x ∧ x < x0 + 14 ∧ y0 + 2 ≤ y ∧ y < y0 + 14
  · have e1 := h1.1 (Int.toNat (x - x0)) (Int.toNat (y - y0)) (by omega) (by omega)
    have e2 := h2.1 (Int.toNat (x - x0)) (Int.toNat (y - y0)) (by omega) (by omega)
    have hx : x0 + ((Int.toNat (x - x0) : Nat) : Int) = x := by omega
    have hy : y0 + ((Int.toNat (y - y0) : Nat) : Int) = y := by omega
    rw [hx, hy] at e1 e2; exact e1.trans e2.symm
  · rw [h1.2 (x, y) (by omega), h2.2 (x, y) (by omega)]

/-- 10 种精确终态灰烬的标准坐标表（以最小外接盒左上角对齐原点 `(0, 0)`）。 -/
def ash0Empty : List Coord := []
def ash1BlinkerV : List Coord := [(0, 0), (0, 1), (0, 2)]
def ash2BlinkerH : List Coord := [(0, 0), (1, 0), (2, 0)]
def ash3Block : List Coord := [(0, 0), (0, 1), (1, 0), (1, 1)]
def ash4Tub : List Coord := [(0, 1), (1, 0), (1, 2), (2, 1)]
def ash5BeehiveV : List Coord := [(0, 1), (0, 2), (1, 0), (1, 3), (2, 1), (2, 2)]
def ash6BeehiveH : List Coord := [(0, 1), (1, 0), (1, 2), (2, 0), (2, 2), (3, 1)]
def ash7Pond : List Coord := [(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)]
def ash8TrafficA : List Coord :=
  [(0, 2), (0, 3), (0, 4), (2, 0), (2, 6), (3, 0), (3, 6), (4, 0), (4, 6), (6, 2), (6, 3), (6, 4)]
def ash9TrafficB : List Coord :=
  [(0, 4), (1, 4), (2, 4), (4, 0), (4, 1), (4, 2), (4, 6), (4, 7), (4, 8), (6, 4), (7, 4), (8, 4)]

/-- 全部 10 种允许终态灰烬标准格局列表。 -/
def allowedAsh10Grids : List Grid :=
  [gridOfCoords ash0Empty, gridOfCoords ash1BlinkerV, gridOfCoords ash2BlinkerH,
   gridOfCoords ash3Block, gridOfCoords ash4Tub, gridOfCoords ash5BeehiveV,
   gridOfCoords ash6BeehiveH, gridOfCoords ash7Pond, gridOfCoords ash8TrafficA,
   gridOfCoords ash9TrafficB]

def ashMaskOfCoords (L : List Coord) : Nat :=
  L.foldl (fun acc p => acc ||| (1 <<< (Int.toNat p.2 * 16 + Int.toNat p.1))) 0

def ashSpecEntry (L : List Coord) (w h : Nat) : Nat × Nat × Nat :=
  (w, h, ashMaskOfCoords L)

def allowedAsh9NonEmptySpecs : List (Nat × Nat × Nat) :=
  [ ashSpecEntry ash1BlinkerV 1 3,
    ashSpecEntry ash2BlinkerH 3 1,
    ashSpecEntry ash3Block    2 2,
    ashSpecEntry ash4Tub      3 3,
    ashSpecEntry ash5BeehiveV 3 4,
    ashSpecEntry ash6BeehiveH 4 3,
    ashSpecEntry ash7Pond     4 4,
    ashSpecEntry ash8TrafficA 7 7,
    ashSpecEntry ash9TrafficB 9 9 ]

private def findMinRow16 (b : Nat) : Nat → Nat
  | 0 => 16
  | r + 1 =>
    let y := 15 - r
    if ((b >>> (y * 16)) &&& 0xFFFF) != 0 then y else findMinRow16 b r

private def rowOr16 (b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc => rowOr16 b r (acc ||| ((b >>> (r * 16)) &&& 0xFFFF))

private def findMinCol16 (colMask : Nat) : Nat → Nat
  | 0 => 16
  | r + 1 =>
    let x := 15 - r
    if ((colMask >>> x) &&& 1) != 0 then x else findMinCol16 colMask r

/-- 判定 `16×16` 安全位板 `b` 是否精确等于 10 种标准灰烬之一的平移副本（显式核验不跨行）。 -/
def isAllowedAsh10Bitboard (b : Nat) : Bool :=
  if b == 0 then true
  else
    let my := findMinRow16 b 16
    let mx := findMinCol16 (rowOr16 b 16 0) 16
    let sh := my * 16 + mx
    Nat.ble 2 mx && Nat.ble 2 my &&
    allowedAsh9NonEmptySpecs.any (fun (w, h, m) =>
      Nat.ble (mx + w) 14 && Nat.ble (my + h) 14 && (m <<< sh) == b)

private theorem testBit_ashMaskOfCoords_aux (L : List Coord) (w h : Nat)
    (hbd : ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 < (w : Int) ∧ 0 ≤ p.2 ∧ p.2 < (h : Int))
    (hw : w ≤ 14) (_hh : h ≤ 14) :
    ∀ (k : Nat),
      (ashMaskOfCoords L).testBit k =
        decide (k % 16 < w ∧ k / 16 < h ∧ ((((k % 16 : Nat) : Int)), (((k / 16 : Nat) : Int))) ∈ L) := by
  have hfold : ∀ (xs : List Coord) (acc : Nat),
      (∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 < (w : Int) ∧ 0 ≤ p.2 ∧ p.2 < (h : Int)) →
      ∀ k : Nat,
        (xs.foldl (fun a p => a ||| (1 <<< (Int.toNat p.2 * 16 + Int.toNat p.1))) acc).testBit k =
          (acc.testBit k || decide (k % 16 < w ∧ k / 16 < h ∧ ((((k % 16 : Nat) : Int)), (((k / 16 : Nat) : Int))) ∈ xs)) := by
    intro xs
    induction xs with
    | nil => intro acc _ k; simp
    | cons p tl ih =>
      intro acc hxs k
      simp only [List.foldl_cons]
      rw [ih (acc ||| (1 <<< (Int.toNat p.2 * 16 + Int.toNat p.1)))
          (fun q hq => hxs q (List.Mem.tail _ hq)) k]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hp := hxs p (List.Mem.head _)
      have h1 : (decide (k ≥ Int.toNat p.2 * 16 + Int.toNat p.1) &&
                 (1 : Nat).testBit (k - (Int.toNat p.2 * 16 + Int.toNat p.1))) =
                decide (k % 16 < w ∧ k / 16 < h ∧ ((((k % 16 : Nat) : Int)), (((k / 16 : Nat) : Int))) = p) := by
        by_cases heq : k = Int.toNat p.2 * 16 + Int.toNat p.1
        · subst heq
          have hdiv : (Int.toNat p.2 * 16 + Int.toNat p.1) / 16 = Int.toNat p.2 := by omega
          have hmod : (Int.toNat p.2 * 16 + Int.toNat p.1) % 16 = Int.toNat p.1 := by omega
          have hpx : Int.toNat p.1 < w := by omega
          have hpy : Int.toNat p.2 < h := by omega
          have hpeq : ((((Int.toNat p.1 : Nat) : Int)), (((Int.toNat p.2 : Nat) : Int))) = p :=
            Prod.ext (by omega) (by omega)
          have hsub0 : Int.toNat p.2 * 16 + Int.toNat p.1 - (Int.toNat p.2 * 16 + Int.toNat p.1) = 0 := Nat.sub_self _
          rw [hsub0, hdiv, hmod]
          have hrhs : decide (Int.toNat p.1 < w ∧ Int.toNat p.2 < h ∧
              ((((Int.toNat p.1 : Nat) : Int)), (((Int.toNat p.2 : Nat) : Int))) = p) = true :=
            decide_eq_true ⟨hpx, hpy, hpeq⟩
          rw [hrhs]
          simp [show (1 : Nat).testBit 0 = true from rfl]
        · have hfalse1 : (decide (k ≥ Int.toNat p.2 * 16 + Int.toNat p.1) &&
                          (1 : Nat).testBit (k - (Int.toNat p.2 * 16 + Int.toNat p.1))) = false := by
            by_cases hge : k ≥ Int.toNat p.2 * 16 + Int.toNat p.1
            · have hpos : k - (Int.toNat p.2 * 16 + Int.toNat p.1) ≥ 1 := by omega
              have ht0 : (1 : Nat).testBit (k - (Int.toNat p.2 * 16 + Int.toNat p.1)) = false :=
                testBit_false_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
                  (Nat.pow_le_pow_right (by omega : 0 < 2) hpos))
              simp [ht0]
            · simp [hge]
          have hfalse2 : decide (k % 16 < w ∧ k / 16 < h ∧ ((((k % 16 : Nat) : Int)), (((k / 16 : Nat) : Int))) = p) = false := by
            simp only [decide_eq_false_iff_not]
            rintro ⟨_, _, hpeq⟩
            apply heq
            rcases p with ⟨px, py⟩
            simp only [Prod.mk.injEq] at hpeq
            omega
          rw [hfalse1, hfalse2]
      rw [h1, Bool.or_assoc]
      congr 1
      by_cases ha : (k % 16 < w ∧ k / 16 < h ∧ ((((k % 16 : Nat) : Int)), (((k / 16 : Nat) : Int))) = p) <;>
      by_cases hb : (k % 16 < w ∧ k / 16 < h ∧ ((((k % 16 : Nat) : Int)), (((k / 16 : Nat) : Int))) ∈ tl)
      · rw [decide_eq_true ha, decide_eq_true hb, Bool.true_or]
        exact (decide_eq_true ⟨ha.1, ha.2.1, List.mem_cons.mpr (Or.inl ha.2.2)⟩).symm
      · rw [decide_eq_true ha, decide_eq_false hb, Bool.true_or]
        exact (decide_eq_true ⟨ha.1, ha.2.1, List.mem_cons.mpr (Or.inl ha.2.2)⟩).symm
      · rw [decide_eq_false ha, decide_eq_true hb, Bool.false_or]
        exact (decide_eq_true ⟨hb.1, hb.2.1, List.mem_cons.mpr (Or.inr hb.2.2)⟩).symm
      · rw [decide_eq_false ha, decide_eq_false hb, Bool.false_or]
        symm; apply decide_eq_false
        rintro ⟨h1', h2', hmem⟩
        rcases List.mem_cons.mp hmem with heq | htl
        · exact ha ⟨h1', h2', heq⟩
        · exact hb ⟨h1', h2', htl⟩
  intro k
  simpa [ashMaskOfCoords] using hfold L 0 hbd k

private theorem translate_of_ashMask_shift {x0 y0 : Int} {G : Grid} {b : Nat}
    (henc : EncodesBox 16 16 x0 y0 G b)
    (L : List Coord) (w h mx my : Nat)
    (hbd : ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 < (w : Int) ∧ 0 ≤ p.2 ∧ p.2 < (h : Int))
    (hmx1 : 2 ≤ mx) (hmy1 : 2 ≤ my) (hmx2 : mx + w ≤ 14) (hmy2 : my + h ≤ 14)
    (heq : (ashMaskOfCoords L <<< (my * 16 + mx)) = b) :
    G = translate (-x0 - (mx : Int), -y0 - (my : Int)) (gridOfCoords L) := by
  funext ⟨x, y⟩
  unfold translate coordAdd gridOfCoords
  dsimp only
  by_cases hbox : x0 + 2 ≤ x ∧ x < x0 + 14 ∧ y0 + 2 ≤ y ∧ y < y0 + 14
  · let ux := Int.toNat (x - x0)
    let uy := Int.toNat (y - y0)
    have hux : ux < 16 := by omega
    have huy : uy < 16 := by omega
    have h1 := henc.1 ux uy hux huy
    have hxeq : x0 + (ux : Int) = x := by omega
    have hyeq : y0 + (uy : Int) = y := by omega
    rw [hxeq, hyeq, ← heq, Nat.testBit_shiftLeft] at h1
    rw [h1]
    by_cases hin : my ≤ uy ∧ mx ≤ ux
    · have hge : uy * 16 + ux ≥ my * 16 + mx := by omega
      have hsub : uy * 16 + ux - (my * 16 + mx) = (uy - my) * 16 + (ux - mx) := by omega
      rw [decide_eq_true hge, Bool.true_and, hsub,
          testBit_ashMaskOfCoords_aux L w h hbd (by omega) (by omega)]
      have hmod : ((uy - my) * 16 + (ux - mx)) % 16 = ux - mx := by omega
      have hdiv : ((uy - my) * 16 + (ux - mx)) / 16 = uy - my := by omega
      rw [hmod, hdiv]
      apply decide_eq_decide.mpr
      have hc : ((((ux - mx : Nat) : Int)), (((uy - my : Nat) : Int))) = (x + (-x0 - (mx : Int)), y + (-y0 - (my : Int))) :=
        Prod.ext (by omega) (by omega)
      rw [hc]
      constructor
      · exact fun h' => h'.2.2
      · intro hm
        have hb := hbd _ hm
        exact ⟨by omega, by omega, hm⟩
    · have hnotmem : (x + (-x0 - (mx : Int)), y + (-y0 - (my : Int))) ∉ L := by
        intro hm; have hb := hbd _ hm; omega
      rw [decide_eq_false hnotmem]
      by_cases hge : uy * 16 + ux ≥ my * 16 + mx
      · rw [decide_eq_true hge, Bool.true_and, testBit_ashMaskOfCoords_aux L w h hbd (by omega) (by omega)]
        simp only [decide_eq_false_iff_not]
        intro ⟨hmod_lt, _, _⟩
        have hlt_ux : ux < mx := by omega
        have hlt_my : my < uy := by omega
        have hmod_ge : (uy * 16 + ux - (my * 16 + mx)) % 16 ≥ 16 - mx := by
          have : uy * 16 + ux - (my * 16 + mx) = (uy - my - 1) * 16 + (16 + ux - mx) := by omega
          rw [this]; omega
        omega
      · simp [hge]
  · rw [henc.2 (x, y) (by omega)]
    have hnotmem : (x + (-x0 - (mx : Int)), y + (-y0 - (my : Int))) ∉ L := by
      intro hm; have hb := hbd _ hm; omega
    exact (decide_eq_false hnotmem).symm

/-- 若 `16×16` 安全位板 `b` 通过 `isAllowedAsh10Bitboard` 检验且编码格局 `G`，
    则 `G` 精确平移等价于 `allowedAsh10Grids`（10 种标准灰烬）之一。 -/
theorem allowedAsh10_of_bitboard {x0 y0 : Int} {G : Grid} {b : Nat}
    (henc : EncodesBox 16 16 x0 y0 G b)
    (hok : isAllowedAsh10Bitboard b = true) :
    ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, G = translate v ash := by
  unfold isAllowedAsh10Bitboard at hok
  cases hb0 : (b == 0) with
  | true =>
    have hb : b = 0 := beq_iff_eq.mp hb0
    subst hb
    refine ⟨(0, 0), gridOfCoords ash0Empty, List.Mem.head _, ?_⟩
    rw [encodesBox_of_zero henc]
    funext p; rfl
  | false =>
    rw [hb0] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
    let my := findMinRow16 b 16
    let mx := findMinCol16 (rowOr16 b 16 0) 16
    simp only [Bool.and_eq_true, Nat.ble_eq, allowedAsh9NonEmptySpecs, ashSpecEntry,
      List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨hmx1, hmy1⟩, hcases⟩
    rcases hcases with ⟨⟨hmx2, hmy2⟩, heq⟩ | ⟨⟨hmx2, hmy2⟩, heq⟩ | ⟨⟨hmx2, hmy2⟩, heq⟩ |
                       ⟨⟨hmx2, hmy2⟩, heq⟩ | ⟨⟨hmx2, hmy2⟩, heq⟩ | ⟨⟨hmx2, hmy2⟩, heq⟩ |
                       ⟨⟨hmx2, hmy2⟩, heq⟩ | ⟨⟨hmx2, hmy2⟩, heq⟩ | ⟨⟨hmx2, hmy2⟩, heq⟩
    · exact ⟨_, gridOfCoords ash1BlinkerV, by simp [allowedAsh10Grids],
        translate_of_ashMask_shift henc ash1BlinkerV 1 3 mx my (by decide) hmx1 hmy1 hmx2 hmy2 heq⟩
    · exact ⟨_, gridOfCoords ash2BlinkerH, by simp [allowedAsh10Grids],
        translate_of_ashMask_shift henc ash2BlinkerH 3 1 mx my (by decide) hmx1 hmy1 hmx2 hmy2 heq⟩
    · exact ⟨_, gridOfCoords ash3Block, by simp [allowedAsh10Grids],
        translate_of_ashMask_shift henc ash3Block 2 2 mx my (by decide) hmx1 hmy1 hmx2 hmy2 heq⟩
    · exact ⟨_, gridOfCoords ash4Tub, by simp [allowedAsh10Grids],
        translate_of_ashMask_shift henc ash4Tub 3 3 mx my (by decide) hmx1 hmy1 hmx2 hmy2 heq⟩
    · exact ⟨_, gridOfCoords ash5BeehiveV, by simp [allowedAsh10Grids],
        translate_of_ashMask_shift henc ash5BeehiveV 3 4 mx my (by decide) hmx1 hmy1 hmx2 hmy2 heq⟩
    · exact ⟨_, gridOfCoords ash6BeehiveH, by simp [allowedAsh10Grids],
        translate_of_ashMask_shift henc ash6BeehiveH 4 3 mx my (by decide) hmx1 hmy1 hmx2 hmy2 heq⟩
    · exact ⟨_, gridOfCoords ash7Pond, by simp [allowedAsh10Grids],
        translate_of_ashMask_shift henc ash7Pond 4 4 mx my (by decide) hmx1 hmy1 hmx2 hmy2 heq⟩
    · exact ⟨_, gridOfCoords ash8TrafficA, by simp [allowedAsh10Grids],
        translate_of_ashMask_shift henc ash8TrafficA 7 7 mx my (by decide) hmx1 hmy1 hmx2 hmy2 heq⟩
    · exact ⟨_, gridOfCoords ash9TrafficB, by simp [allowedAsh10Grids],
        translate_of_ashMask_shift henc ash9TrafficB 9 9 mx my (by decide) hmx1 hmy1 hmx2 hmy2 heq⟩

/-! ## 三、纯内核穷举验证全部 168 组 `|L| = 3` 对与全部 4,377 组 `|L| = 4` BFS 三元组 -/

/-- `16×16` 位板以 `(x0, y0) = (-6, -7)` 为左下原点，故 `(0, 0)` 对应 `(ux, uy) = (6, 7)`。 -/
def spBitU (ux uy : Nat) : Nat := 1 <<< (uy * 16 + ux)

def adj2U (x1 y1 x2 y2 : Nat) : Bool :=
  Nat.ble x1 (x2 + 2) && Nat.ble x2 (x1 + 2) && Nat.ble y1 (y2 + 2) && Nat.ble y2 (y1 + 2)

/-- 检验位板 `b` 经 `T` 步安全演化达 `bT`，且再经 2 步回到 `bT`（精确周期-2）并命中 10 种标准灰烬。 -/
def checkBitboardSettles (T b : Nat) : Bool :=
  match swarIter16 T b with
  | none => false
  | some bT =>
    match swarIter16 2 bT with
    | none => false
    | some bT2 => (bT2 == bT) && isAllowedAsh10Bitboard bT

/-- 5-点基本楔区 `{(1,0), (1,1), (2,0), (2,1), (2,2)}` 在偏移 `(6, 7)` 下的无符号坐标。 -/
def wedge5U : List (Nat × Nat) := [(7, 7), (7, 8), (8, 7), (8, 8), (8, 9)]

/-- 检验全部 168 个 `|L| = 3` 连通构型在 `T = 2` 步后即周期-2 且命中标准灰烬。 -/
def checkAll3Connected : Bool :=
  let b0 := spBitU 6 7
  wedge5U.all fun (x1, y1) =>
    let b1 := b0 ||| spBitU x1 y1
    spAllNat 7 fun dx2 =>
      let x2 := 4 + dx2
      spAllNat 7 fun dy2 =>
        let y2 := 5 + dy2
        if adj2U 6 7 x2 y2 || adj2U x1 y1 x2 y2 then
          checkBitboardSettles 2 (b1 ||| spBitU x2 y2)
        else true

/-- 检验全部 168 组 `|L| = 3` 连通构型在 `T = 11` 时刻同样直接命中 `allowedAsh10Grids`。 -/
def checkAll3ConnectedT11 : Bool :=
  let b0 := spBitU 6 7
  wedge5U.all fun (x1, y1) =>
    let b1 := b0 ||| spBitU x1 y1
    spAllNat 7 fun dx2 =>
      let x2 := 4 + dx2
      spAllNat 7 fun dy2 =>
        let y2 := 5 + dy2
        if adj2U 6 7 x2 y2 || adj2U x1 y1 x2 y2 then
          checkBitboardSettles 11 (b1 ||| spBitU x2 y2)
        else true

/-- 检验全部 4,377 个 `|L| = 4` BFS 连通构型在 `T = 11` 步后即周期-2 且命中 10 种标准灰烬之一。 -/
def checkOne4Wedge (x1 y1 : Nat) : Bool :=
  let b1 := spBitU 6 7 ||| spBitU x1 y1
  spAllNat 7 fun dx2 =>
    let x2 := 4 + dx2
    spAllNat 7 fun dy2 =>
      let y2 := 5 + dy2
      if adj2U 6 7 x2 y2 || adj2U x1 y1 x2 y2 then
        let b2 := b1 ||| spBitU x2 y2
        let k2 := y2 * 16 + x2
        spAllNat 11 fun dx3 =>
          let x3 := 2 + dx3
          spAllNat 11 fun dy3 =>
            let y3 := 3 + dy3
            let a01 := adj2U 6 7 x3 y3 || adj2U x1 y1 x3 y3
            if a01 || adj2U x2 y2 x3 y3 then
              if a01 && Nat.blt (y3 * 16 + x3) k2 then true
              else checkBitboardSettles 11 (b2 ||| spBitU x3 y3)
            else true
      else true

theorem checkAll3Connected_ok : checkAll3Connected = true := rfl
theorem checkAll3ConnectedT11_ok : checkAll3ConnectedT11 = true := rfl
theorem check4Wedge_7_7_ok : checkOne4Wedge 7 7 = true := rfl
theorem check4Wedge_7_8_ok : checkOne4Wedge 7 8 = true := rfl
theorem check4Wedge_8_7_ok : checkOne4Wedge 8 7 = true := rfl
theorem check4Wedge_8_8_ok : checkOne4Wedge 8 8 = true := rfl
theorem check4Wedge_8_9_ok : checkOne4Wedge 8 9 = true := rfl

private theorem encodesBox_of_coords_sp (L : List Coord)
    (hbd : ∀ p ∈ L, -4 ≤ p.1 ∧ p.1 ≤ 7 ∧ -5 ≤ p.2 ∧ p.2 ≤ 6) :
    EncodesBox 16 16 (-6) (-7) (gridOfCoords L)
      (L.foldl (fun acc p => acc ||| spBitU (Int.toNat (p.1 + 6)) (Int.toNat (p.2 + 7))) 0) := by
  have hfold : ∀ (xs : List Coord) (acc : Nat),
      (∀ p ∈ xs, -4 ≤ p.1 ∧ p.1 ≤ 7 ∧ -5 ≤ p.2 ∧ p.2 ≤ 6) →
      ∀ x y : Nat, x < 16 → y < 16 →
        (xs.foldl (fun a p => a ||| spBitU (Int.toNat (p.1 + 6)) (Int.toNat (p.2 + 7))) acc).testBit (y * 16 + x) =
          (acc.testBit (y * 16 + x) || decide (((-6 : Int) + (x : Int), (-7 : Int) + (y : Int)) ∈ xs)) := by
    intro xs
    induction xs with
    | nil => intro acc _ x y _ _; simp
    | cons p tl ih =>
      intro acc hxs x y hx hy
      simp only [List.foldl_cons]
      rw [ih (acc ||| spBitU (Int.toNat (p.1 + 6)) (Int.toNat (p.2 + 7)))
          (fun q hq => hxs q (List.Mem.tail _ hq)) x y hx hy]
      rw [Nat.testBit_or, spBitU, Nat.testBit_shiftLeft]
      have hp := hxs p (List.Mem.head _)
      have h1 : (decide (y * 16 + x ≥ Int.toNat (p.2 + 7) * 16 + Int.toNat (p.1 + 6)) &&
                 (1 : Nat).testBit (y * 16 + x - (Int.toNat (p.2 + 7) * 16 + Int.toNat (p.1 + 6)))) =
                decide (((-6 : Int) + (x : Int), (-7 : Int) + (y : Int)) = p) := by
        by_cases heq : y * 16 + x = Int.toNat (p.2 + 7) * 16 + Int.toNat (p.1 + 6)
        · have hpeq : ((-6 : Int) + (x : Int), (-7 : Int) + (y : Int)) = p :=
            Prod.ext (by omega) (by omega)
          rw [heq, Nat.sub_self, decide_eq_true hpeq]
          simp [show (1 : Nat).testBit 0 = true from rfl]
        · have hfalse1 : (decide (y * 16 + x ≥ Int.toNat (p.2 + 7) * 16 + Int.toNat (p.1 + 6)) &&
                          (1 : Nat).testBit (y * 16 + x - (Int.toNat (p.2 + 7) * 16 + Int.toNat (p.1 + 6)))) = false := by
            by_cases hge : y * 16 + x ≥ Int.toNat (p.2 + 7) * 16 + Int.toNat (p.1 + 6)
            · have hpos : y * 16 + x - (Int.toNat (p.2 + 7) * 16 + Int.toNat (p.1 + 6)) ≥ 1 := by omega
              have ht0 : (1 : Nat).testBit (y * 16 + x - (Int.toNat (p.2 + 7) * 16 + Int.toNat (p.1 + 6))) = false :=
                testBit_false_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
                  (Nat.pow_le_pow_right (by omega : 0 < 2) hpos))
              simp [ht0]
            · simp [hge]
          have hfalse2 : decide (((-6 : Int) + (x : Int), (-7 : Int) + (y : Int)) = p) = false := by
            simp only [decide_eq_false_iff_not]
            intro hpeq; apply heq
            rcases p with ⟨px, py⟩
            simp only [Prod.mk.injEq] at hpeq; omega
          rw [hfalse1, hfalse2]
      rw [h1, Bool.or_assoc]
      congr 1
      by_cases ha : ((-6 : Int) + (x : Int), (-7 : Int) + (y : Int)) = p <;>
      by_cases hb : ((-6 : Int) + (x : Int), (-7 : Int) + (y : Int)) ∈ tl <;>
      simp [ha, hb, List.mem_cons]
  refine ⟨fun x y hx hy => ?_, fun p hout => ?_⟩
  · simpa [gridOfCoords] using (hfold L 0 hbd x y hx hy).symm
  · unfold gridOfCoords
    simp only [decide_eq_false_iff_not]
    intro hm; have := hbd p hm; omega

private theorem settle_of_checkBitboardSettles {G : Grid} {T b : Nat}
    (henc : EncodesBox 16 16 (-6) (-7) G b)
    (hok : checkBitboardSettles T b = true) :
    evolve G (T + 2) = evolve G T ∧
    ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve G T = translate v ash := by
  unfold checkBitboardSettles at hok
  cases h1 : swarIter16 T b with
  | none => rw [h1] at hok; cases hok
  | some bT =>
    rw [h1] at hok; dsimp only at hok
    cases h2 : swarIter16 2 bT with
    | none => rw [h2] at hok; cases hok
    | some bT2 =>
      rw [h2] at hok; dsimp only at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨hbEq, hash⟩
      have hencT := swarIter16_sound T G b bT henc h1
      have hencT2 := swarIter16_sound 2 (evolve G T) bT bT2 hencT h2
      rw [hbEq] at hencT2
      rw [evolve_add_sp] at hencT2
      exact ⟨encodesBox_eq_grid hencT2 hencT, allowedAsh10_of_bitboard hencT hash⟩

private theorem sym8_list_equiv (s : Sym8) (L L' : List Coord) (w : Coord)
    (h1 : L.all (fun p => decide (coordAdd (sym8Apply (sym8Inv s) p) w ∈ L')) = true)
    (h2 : L'.all (fun q => decide (sym8Apply s (coordSub q w) ∈ L)) = true) :
    (fun q => gridOfCoords L (sym8Apply s q)) = translate w (gridOfCoords L') := by
  funext q
  unfold gridOfCoords translate
  apply decide_eq_decide.mpr
  constructor
  · intro hm
    have h := List.all_eq_true.mp h1 _ hm
    rw [decide_eq_true_eq, sym8Apply_inv_left] at h
    exact h
  · intro hm
    have h := List.all_eq_true.mp h2 _ hm
    rw [decide_eq_true_eq, coordSub_add_cancel] at h
    exact h

/-- `Sym8` 保持 `allowedAsh10Grids` 在平移意义下的封闭性（全部 80 组映射均经纯内核 `rfl` 毫秒验证）。 -/
private theorem sym8_preserves_allowedAsh10 :
    ∀ (s : Sym8), ∀ ash ∈ allowedAsh10Grids,
      ∃ (w : Coord), ∃ ash' ∈ allowedAsh10Grids,
        (fun q => ash (sym8Apply s q)) = translate w ash' := by
  intro s ash hash
  simp only [allowedAsh10Grids, List.mem_cons, List.not_mem_nil, or_false] at hash
  rcases hash with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 0), gridOfCoords ash0Empty, by simp [allowedAsh10Grids], funext fun _ => rfl⟩
  · cases s
    · exact ⟨(0, 0), gridOfCoords ash1BlinkerV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash2BlinkerH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 2), gridOfCoords ash1BlinkerV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 0), gridOfCoords ash2BlinkerH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash1BlinkerV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 2), gridOfCoords ash1BlinkerV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash2BlinkerH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 0), gridOfCoords ash2BlinkerH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
  · cases s
    · exact ⟨(0, 0), gridOfCoords ash2BlinkerH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 2), gridOfCoords ash1BlinkerV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 0), gridOfCoords ash2BlinkerH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash1BlinkerV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 0), gridOfCoords ash2BlinkerH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash2BlinkerH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash1BlinkerV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 2), gridOfCoords ash1BlinkerV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
  · cases s
    · exact ⟨(0, 0), gridOfCoords ash3Block, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 1), gridOfCoords ash3Block, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(1, 1), gridOfCoords ash3Block, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(1, 0), gridOfCoords ash3Block, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(1, 0), gridOfCoords ash3Block, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 1), gridOfCoords ash3Block, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash3Block, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(1, 1), gridOfCoords ash3Block, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
  · cases s
    · exact ⟨(0, 0), gridOfCoords ash4Tub, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 2), gridOfCoords ash4Tub, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 2), gridOfCoords ash4Tub, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 0), gridOfCoords ash4Tub, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 0), gridOfCoords ash4Tub, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 2), gridOfCoords ash4Tub, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash4Tub, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 2), gridOfCoords ash4Tub, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
  · cases s
    · exact ⟨(0, 0), gridOfCoords ash5BeehiveV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 2), gridOfCoords ash6BeehiveH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 3), gridOfCoords ash5BeehiveV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(3, 0), gridOfCoords ash6BeehiveH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 0), gridOfCoords ash5BeehiveV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 3), gridOfCoords ash5BeehiveV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash6BeehiveH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(3, 2), gridOfCoords ash6BeehiveH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
  · cases s
    · exact ⟨(0, 0), gridOfCoords ash6BeehiveH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 3), gridOfCoords ash5BeehiveV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(3, 2), gridOfCoords ash6BeehiveH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 0), gridOfCoords ash5BeehiveV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(3, 0), gridOfCoords ash6BeehiveH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 2), gridOfCoords ash6BeehiveH, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash5BeehiveV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(2, 3), gridOfCoords ash5BeehiveV, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
  · cases s
    · exact ⟨(0, 0), gridOfCoords ash7Pond, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 3), gridOfCoords ash7Pond, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(3, 3), gridOfCoords ash7Pond, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(3, 0), gridOfCoords ash7Pond, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(3, 0), gridOfCoords ash7Pond, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 3), gridOfCoords ash7Pond, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash7Pond, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(3, 3), gridOfCoords ash7Pond, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
  · cases s
    · exact ⟨(0, 0), gridOfCoords ash8TrafficA, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 6), gridOfCoords ash8TrafficA, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(6, 6), gridOfCoords ash8TrafficA, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(6, 0), gridOfCoords ash8TrafficA, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(6, 0), gridOfCoords ash8TrafficA, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 6), gridOfCoords ash8TrafficA, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash8TrafficA, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(6, 6), gridOfCoords ash8TrafficA, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
  · cases s
    · exact ⟨(0, 0), gridOfCoords ash9TrafficB, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 8), gridOfCoords ash9TrafficB, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(8, 8), gridOfCoords ash9TrafficB, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(8, 0), gridOfCoords ash9TrafficB, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(8, 0), gridOfCoords ash9TrafficB, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 8), gridOfCoords ash9TrafficB, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(0, 0), gridOfCoords ash9TrafficB, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩
    · exact ⟨(8, 8), gridOfCoords ash9TrafficB, by simp [allowedAsh10Grids], sym8_list_equiv _ _ _ _ rfl rfl⟩

/-- 将平移+`D₄` 对称化后格局的周期-2 与灰烬分类结果拉回原格局。 -/
private theorem pullback_settle_and_ash (L : List Coord) (v : Coord) (s : Sym8) (T : Nat)
    (h : evolve (gridOfCoords (L.map (fun p => sym8Apply s (coordSub p v)))) (T + 2) =
         evolve (gridOfCoords (L.map (fun p => sym8Apply s (coordSub p v)))) T ∧
         ∃ (u : Coord), ∃ ash ∈ allowedAsh10Grids,
           evolve (gridOfCoords (L.map (fun p => sym8Apply s (coordSub p v)))) T = translate u ash) :
    evolve (gridOfCoords L) (T + 2) = evolve (gridOfCoords L) T ∧
    ∃ (w : Coord), ∃ ash' ∈ allowedAsh10Grids, evolve (gridOfCoords L) T = translate w ash' := by
  have heq_init : gridOfCoords (L.map (fun p => sym8Apply s (coordSub p v))) =
      fun q => translate v (gridOfCoords L) (sym8Apply (sym8Inv s) q) :=
    (gridOfCoords_translate_sym8 v s L).symm
  have hev_pull : ∀ t (p : Coord),
      evolve (gridOfCoords L) t p =
      evolve (gridOfCoords (L.map (fun q => sym8Apply s (coordSub q v)))) t (sym8Apply s (coordSub p v)) := by
    intro t p
    rw [heq_init, evolve_sym8 (sym8Inv s) (translate v (gridOfCoords L)) t,
        evolve_translate v (gridOfCoords L) t, sym8Apply_inv_left]
    have hsub : coordAdd (coordSub p v) v = p := by
      rcases p with ⟨px, py⟩; rcases v with ⟨vx, vy⟩
      simp only [coordAdd, coordSub, Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    rw [hsub]
  refine ⟨?_, ?_⟩
  · funext p
    rw [hev_pull (T + 2) p, hev_pull T p, h.1]
  · rcases h.2 with ⟨u, ash, hash, hevT⟩
    rcases sym8_preserves_allowedAsh10 s ash hash with ⟨w0, ash', hash', hsym_ash⟩
    refine ⟨coordAdd (coordSub (0, 0) v) (coordAdd (sym8Apply (sym8Inv s) u) w0), ash', hash', ?_⟩
    funext p
    rw [hev_pull T p, hevT]
    have hpt : coordAdd (sym8Apply s (coordSub p v)) u =
        sym8Apply s (coordAdd (coordSub p v) (sym8Apply (sym8Inv s) u)) := by
      rw [sym8Apply_coordAdd, sym8Apply_inv_right]
    unfold translate
    rw [hpt]
    have ha := congrFun hsym_ash (coordAdd (coordSub p v) (sym8Apply (sym8Inv s) u))
    dsimp only [translate] at ha
    rw [ha]
    congr 1
    rcases p with ⟨px, py⟩; rcases v with ⟨vx, vy⟩
    rcases sym8Apply (sym8Inv s) u with ⟨ux, uy⟩; rcases w0 with ⟨wx, wy⟩
    simp only [coordAdd, coordSub, Prod.mk.injEq]; exact ⟨by omega, by omega⟩

/-! ## 四、全平面 `ℤ²` 上任意 `|L| ≤ 3` 与 `|L| ≤ 4` 有限构型主定理 -/

private theorem adj2U_of_adj2 {p q : Coord} (hp : -4 ≤ p.1 ∧ p.1 ≤ 7 ∧ -5 ≤ p.2 ∧ p.2 ≤ 6)
    (hq : -4 ≤ q.1 ∧ q.1 ≤ 7 ∧ -5 ≤ q.2 ∧ q.2 ≤ 6) (h : Adj2 p q) :
    adj2U (Int.toNat (p.1 + 6)) (Int.toNat (p.2 + 7))
          (Int.toNat (q.1 + 6)) (Int.toNat (q.2 + 7)) = true := by
  unfold adj2U Adj2 at *
  simp only [Bool.and_eq_true, Nat.ble_eq]; omega

private theorem connected3_canonical_settle (T : Nat)
    (hck : (let b0 := spBitU 6 7
            wedge5U.all fun (x1, y1) =>
              let b1 := b0 ||| spBitU x1 y1
              spAllNat 7 fun dx2 =>
                let x2 := 4 + dx2
                spAllNat 7 fun dy2 =>
                  let y2 := 5 + dy2
                  if adj2U 6 7 x2 y2 || adj2U x1 y1 x2 y2 then
                    checkBitboardSettles T (b1 ||| spBitU x2 y2)
                  else true) = true)
    (q1 q2 : Coord)
    (hq1 : q1 ∈ ([(1, 0), (1, 1), (2, 0), (2, 1), (2, 2)] : List Coord))
    (hq2 : Adj2 (0, 0) q2 ∨ Adj2 q1 q2) :
    evolve (gridOfCoords [(0, 0), q1, q2]) (T + 2) = evolve (gridOfCoords [(0, 0), q1, q2]) T ∧
    ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords [(0, 0), q1, q2]) T = translate v ash := by
  have hq1_bd : 1 ≤ q1.1 ∧ q1.1 ≤ 2 ∧ 0 ≤ q1.2 ∧ q1.2 ≤ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
    rcases hq1 with rfl | rfl | rfl | rfl | rfl <;> omega
  have hq2_bd : -2 ≤ q2.1 ∧ q2.1 ≤ 4 ∧ -2 ≤ q2.2 ∧ q2.2 ≤ 4 := by
    rcases hq2 with h | h <;> unfold Adj2 at h <;> omega
  have hw_mem : (Int.toNat (q1.1 + 6), Int.toNat (q1.2 + 7)) ∈ wedge5U := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
    rcases hq1 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hall := List.all_eq_true.mp hck _ hw_mem
  dsimp only at hall
  have hx2_lt : Int.toNat (q2.1 + 2) < 7 := by omega
  have hy2_lt : Int.toNat (q2.2 + 2) < 7 := by omega
  have hstep1 := spAllNat_true 7 _ hall (Int.toNat (q2.1 + 2)) hx2_lt
  have hstep2 := spAllNat_true 7 _ hstep1 (Int.toNat (q2.2 + 2)) hy2_lt
  have hx2_eq : 4 + Int.toNat (q2.1 + 2) = Int.toNat (q2.1 + 6) := by omega
  have hy2_eq : 5 + Int.toNat (q2.2 + 2) = Int.toNat (q2.2 + 7) := by omega
  rw [hx2_eq, hy2_eq] at hstep2
  have hadj : (adj2U 6 7 (Int.toNat (q2.1 + 6)) (Int.toNat (q2.2 + 7)) ||
               adj2U (Int.toNat (q1.1 + 6)) (Int.toNat (q1.2 + 7))
                     (Int.toNat (q2.1 + 6)) (Int.toNat (q2.2 + 7))) = true := by
    rw [Bool.or_eq_true]
    rcases hq2 with h | h
    · left; exact adj2U_of_adj2 (by omega) (by omega) h
    · right; exact adj2U_of_adj2 (by omega) (by omega) h
  rw [hadj] at hstep2; simp only [↓reduceIte] at hstep2
  have henc := encodesBox_of_coords_sp [(0, 0), q1, q2] (by
    intro p hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> omega)
  have hb_eq : ([(0, 0), q1, q2] : List Coord).foldl
      (fun acc p => acc ||| spBitU (Int.toNat (p.1 + 6)) (Int.toNat (p.2 + 7))) 0 =
      spBitU 6 7 ||| spBitU (Int.toNat (q1.1 + 6)) (Int.toNat (q1.2 + 7)) |||
      spBitU (Int.toNat (q2.1 + 6)) (Int.toNat (q2.2 + 7)) := by
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]; rfl
  rw [hb_eq] at henc
  exact settle_of_checkBitboardSettles henc hstep2

private theorem vacuum_settle_and_ash (T : Nat) {g : Grid} (h : step g = vacuumGrid) (hT : 1 ≤ T) :
    evolve g (T + 2) = evolve g T ∧
    ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve g T = translate v ash := by
  have hev : ∀ k ≥ 1, evolve g k = vacuumGrid := by
    intro k hk
    have hk' : k = 1 + (k - 1) := by omega
    rw [hk', ← evolve_add_sp]
    change evolve (step g) (k - 1) = vacuumGrid
    rw [h]; exact evolve_vacuumGrid (k - 1)
  refine ⟨by rw [hev (T + 2) (by omega), hev T hT],
          (0, 0), gridOfCoords ash0Empty, List.Mem.head _, ?_⟩
  rw [hev T hT]; funext p; rfl

/-- **主定理 2（通用 `|L| ≤ 3` 演化终极分类）**：对全平面 `ℤ²` 上任意至多 3 个活细胞的有限构型，
    在 `T = 2` 及 `T = 11` 时均已锁死为周期-2 稳态并精确平移等价于标准灰烬之一。 -/
theorem atMost3_settle_and_ash_at (T : Nat) (hT : 1 ≤ T)
    (hck : (let b0 := spBitU 6 7
            wedge5U.all fun (x1, y1) =>
              let b1 := b0 ||| spBitU x1 y1
              spAllNat 7 fun dx2 =>
                let x2 := 4 + dx2
                spAllNat 7 fun dy2 =>
                  let y2 := 5 + dy2
                  if adj2U 6 7 x2 y2 || adj2U x1 y1 x2 y2 then
                    checkBitboardSettles T (b1 ||| spBitU x2 y2)
                  else true) = true)
    (L : List Coord) (hlen : L.length ≤ 3) :
    evolve (gridOfCoords L) (T + 2) = evolve (gridOfCoords L) T ∧
    ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords L) T = translate v ash := by
  match L with
  | [] | [_] | [_, _] =>
    exact vacuum_settle_and_ash T (atMost2_dies_step1 _ (by simp)) hT
  | [a, b, c] =>
    by_cases hab : a = b
    · subst hab
      have hcon : gridOfCoords [a, a, c] = gridOfCoords [a, c] :=
        gridOfCoords_congr (fun p => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inl h; exact Or.inr h, fun h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩)
      rw [hcon]; exact vacuum_settle_and_ash T (atMost2_dies_step1 _ (by simp)) hT
    by_cases hac : a = c
    · subst hac
      have hcon : gridOfCoords [a, b, a] = gridOfCoords [a, b] :=
        gridOfCoords_congr (fun p => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr h; exact Or.inl h, fun h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩)
      rw [hcon]; exact vacuum_settle_and_ash T (atMost2_dies_step1 _ (by simp)) hT
    by_cases hbc : b = c
    · subst hbc
      have hcon : gridOfCoords [a, b, b] = gridOfCoords [a, b] :=
        gridOfCoords_congr (fun p => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr h; exact Or.inr h, fun h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩)
      rw [hcon]; exact vacuum_settle_and_ash T (atMost2_dies_step1 _ (by simp)) hT
    have hconn : ∀ (q0 q1 q2 : Coord),
        (∀ p, p ∈ ([a, b, c] : List Coord) ↔ p ∈ ([q0, q1, q2] : List Coord)) →
        q0 ≠ q1 → Adj2 q0 q1 → (Adj2 q0 q2 ∨ Adj2 q1 q2) →
        evolve (gridOfCoords [a, b, c]) (T + 2) = evolve (gridOfCoords [a, b, c]) T ∧
        ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords [a, b, c]) T = translate v ash := by
      intro q0 q1 q2 hperm hne01 h01 h012
      rw [gridOfCoords_congr hperm]
      have hsub_ne : coordSub q1 q0 ≠ (0, 0) := by
        intro heq; apply hne01
        rcases q0 with ⟨x0, y0⟩; rcases q1 with ⟨x1, y1⟩
        simp only [coordSub, Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega)
      rcases exists_sym8_wedge (coordSub q1 q0) (by unfold Adj2 at h01; unfold coordSub; omega)
          (by unfold Adj2 at h01; unfold coordSub; omega) (by unfold Adj2 at h01; unfold coordSub; omega)
          (by unfold Adj2 at h01; unfold coordSub; omega) hsub_ne with ⟨s, hs_wedge⟩
      apply pullback_settle_and_ash [q0, q1, q2] q0 s T
      have hq0_zero : sym8Apply s (coordSub q0 q0) = (0, 0) := by
        have : coordSub q0 q0 = (0, 0) := by rcases q0 with ⟨x, y⟩; simp [coordSub]
        rw [this, sym8Apply_zero]
      simp only [List.map_cons, List.map_nil, hq0_zero]
      have h012' : Adj2 (0, 0) (sym8Apply s (coordSub q2 q0)) ∨
                   Adj2 (sym8Apply s (coordSub q1 q0)) (sym8Apply s (coordSub q2 q0)) := by
        rcases h012 with h | h
        · left; simpa [hq0_zero] using adj2_translate_sym8 q0 s h
        · right; exact adj2_translate_sym8 q0 s h
      exact connected3_canonical_settle T hck _ _ hs_wedge h012'
    by_cases h1 : Adj2 a b
    · by_cases h2 : Adj2 a c ∨ Adj2 b c
      · exact hconn a b c (fun _ => Iff.rfl) hab h1 h2
      · have h2' := not_or.mp h2
        have hstep : step (gridOfCoords [a, b, c]) = step (gridOfCoords [a, b]) := by
          have : ([a, b, c] : List Coord) = [a, b] ++ [c] := rfl
          rw [this]
          exact step_disjoint_Linf3_absorb [a, b] [c] (by
            intro x hx y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
            subst hy
            rcases hx with rfl | rfl
            · exact h2'.1
            · exact h2'.2) (by simp)
        exact vacuum_settle_and_ash T (hstep.trans (atMost2_dies_step1 [a, b] (by simp))) hT
    · by_cases h2 : Adj2 a c
      · by_cases h3 : Adj2 b c
        · exact hconn a c b (fun p => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩) hac h2 (Or.inr (adj2_symm h3))
        · have hstep : step (gridOfCoords [a, b, c]) = step (gridOfCoords [a, c]) := by
            rw [gridOfCoords_congr (B := [a, c] ++ [b]) (fun p => by simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩)]
            exact step_disjoint_Linf3_absorb [a, c] [b] (by
              intro x hx y hy
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
              subst hy
              rcases hx with rfl | rfl
              · exact h1
              · exact fun hcb => h3 (adj2_symm hcb)) (by simp)
          exact vacuum_settle_and_ash T (hstep.trans (atMost2_dies_step1 [a, c] (by simp))) hT
      · have hstep : step (gridOfCoords [a, b, c]) = step (gridOfCoords [b, c]) := by
          rw [gridOfCoords_congr (B := [b, c] ++ [a]) (fun p => by simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with h|h|h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h), fun h => by rcases h with h|h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩)]
          exact step_disjoint_Linf3_absorb [b, c] [a] (by
            intro x hx y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
            subst hy
            rcases hx with rfl | rfl
            · exact fun hba => h1 (adj2_symm hba)
            · exact fun hca => h2 (adj2_symm hca)) (by simp)
        exact vacuum_settle_and_ash T (hstep.trans (atMost2_dies_step1 [b, c] (by simp))) hT
  | _ :: _ :: _ :: _ :: _ => simp at hlen

/-- **推论 2A（`|L| ≤ 3` 仅需 `T = 2` 即锁死为周期-2）**。 -/
theorem atMost3_eventually_period2 (L : List Coord) (hlen : L.length ≤ 3) :
    evolve (gridOfCoords L) 4 = evolve (gridOfCoords L) 2 :=
  (atMost3_settle_and_ash_at 2 (by omega) checkAll3Connected_ok L hlen).1

private theorem connected4_canonical_settle
    (q1 q2 q3 : Coord)
    (hq1 : q1 ∈ ([(1, 0), (1, 1), (2, 0), (2, 1), (2, 2)] : List Coord))
    (hq2 : Adj2 (0, 0) q2 ∨ Adj2 q1 q2)
    (hq3 : Adj2 (0, 0) q3 ∨ Adj2 q1 q3 ∨ Adj2 q2 q3) :
    evolve (gridOfCoords [(0, 0), q1, q2, q3]) 13 = evolve (gridOfCoords [(0, 0), q1, q2, q3]) 11 ∧
    ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords [(0, 0), q1, q2, q3]) 11 = translate v ash := by
  have hord : ∀ (r2 r3 : Coord),
      (Adj2 (0, 0) r2 ∨ Adj2 q1 r2) →
      (Adj2 (0, 0) r3 ∨ Adj2 q1 r3 ∨ Adj2 r2 r3) →
      ((Adj2 (0, 0) r3 ∨ Adj2 q1 r3) →
        Int.toNat (r2.2 + 7) * 16 + Int.toNat (r2.1 + 6) ≤
        Int.toNat (r3.2 + 7) * 16 + Int.toNat (r3.1 + 6)) →
      evolve (gridOfCoords [(0, 0), q1, r2, r3]) 13 = evolve (gridOfCoords [(0, 0), q1, r2, r3]) 11 ∧
      ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords [(0, 0), q1, r2, r3]) 11 = translate v ash := by
    intro r2 r3 hr2 hr3 hle23
    have hq1_bd : 1 ≤ q1.1 ∧ q1.1 ≤ 2 ∧ 0 ≤ q1.2 ∧ q1.2 ≤ 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
      rcases hq1 with rfl | rfl | rfl | rfl | rfl <;> omega
    have hr2_bd : -2 ≤ r2.1 ∧ r2.1 ≤ 4 ∧ -2 ≤ r2.2 ∧ r2.2 ≤ 4 := by
      rcases hr2 with h | h <;> unfold Adj2 at h <;> omega
    have hr3_bd : -4 ≤ r3.1 ∧ r3.1 ≤ 6 ∧ -4 ≤ r3.2 ∧ r3.2 ≤ 6 := by
      rcases hr3 with h | h | h <;> unfold Adj2 at h <;> omega
    have hck1 : checkOne4Wedge (Int.toNat (q1.1 + 6)) (Int.toNat (q1.2 + 7)) = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
      rcases hq1 with rfl | rfl | rfl | rfl | rfl
      · exact check4Wedge_7_7_ok
      · exact check4Wedge_7_8_ok
      · exact check4Wedge_8_7_ok
      · exact check4Wedge_8_8_ok
      · exact check4Wedge_8_9_ok
    unfold checkOne4Wedge at hck1
    have h1 := spAllNat_true 7 _ hck1 (Int.toNat (r2.1 + 2)) (by omega)
    have h2 := spAllNat_true 7 _ h1 (Int.toNat (r2.2 + 2)) (by omega)
    have hx2_eq : 4 + Int.toNat (r2.1 + 2) = Int.toNat (r2.1 + 6) := by omega
    have hy2_eq : 5 + Int.toNat (r2.2 + 2) = Int.toNat (r2.2 + 7) := by omega
    dsimp only at h2
    rw [hx2_eq, hy2_eq] at h2
    have hadj2 : (adj2U 6 7 (Int.toNat (r2.1 + 6)) (Int.toNat (r2.2 + 7)) ||
                  adj2U (Int.toNat (q1.1 + 6)) (Int.toNat (q1.2 + 7))
                        (Int.toNat (r2.1 + 6)) (Int.toNat (r2.2 + 7))) = true := by
      rw [Bool.or_eq_true]
      rcases hr2 with h | h
      · left; exact adj2U_of_adj2 (by omega) (by omega) h
      · right; exact adj2U_of_adj2 (by omega) (by omega) h
    rw [hadj2] at h2; simp only [↓reduceIte] at h2
    have h3 := spAllNat_true 11 _ h2 (Int.toNat (r3.1 + 4)) (by omega)
    have h4 := spAllNat_true 11 _ h3 (Int.toNat (r3.2 + 4)) (by omega)
    have hx3_eq : 2 + Int.toNat (r3.1 + 4) = Int.toNat (r3.1 + 6) := by omega
    have hy3_eq : 3 + Int.toNat (r3.2 + 4) = Int.toNat (r3.2 + 7) := by omega
    rw [hx3_eq, hy3_eq] at h4
    have hadj3 : ((adj2U 6 7 (Int.toNat (r3.1 + 6)) (Int.toNat (r3.2 + 7)) ||
                   adj2U (Int.toNat (q1.1 + 6)) (Int.toNat (q1.2 + 7))
                         (Int.toNat (r3.1 + 6)) (Int.toNat (r3.2 + 7))) ||
                  adj2U (Int.toNat (r2.1 + 6)) (Int.toNat (r2.2 + 7))
                        (Int.toNat (r3.1 + 6)) (Int.toNat (r3.2 + 7))) = true := by
      rw [Bool.or_eq_true, Bool.or_eq_true]
      rcases hr3 with h | h | h
      · left; left; exact adj2U_of_adj2 (by omega) (by omega) h
      · left; right; exact adj2U_of_adj2 (by omega) (by omega) h
      · right; exact adj2U_of_adj2 (by omega) (by omega) h
    rw [hadj3] at h4; simp only [↓reduceIte] at h4
    have hnoskip : ((adj2U 6 7 (Int.toNat (r3.1 + 6)) (Int.toNat (r3.2 + 7)) ||
                     adj2U (Int.toNat (q1.1 + 6)) (Int.toNat (q1.2 + 7))
                           (Int.toNat (r3.1 + 6)) (Int.toNat (r3.2 + 7))) &&
                    Nat.blt (Int.toNat (r3.2 + 7) * 16 + Int.toNat (r3.1 + 6))
                            (Int.toNat (r2.2 + 7) * 16 + Int.toNat (r2.1 + 6))) = false := by
      cases ha01 : (adj2U 6 7 (Int.toNat (r3.1 + 6)) (Int.toNat (r3.2 + 7)) ||
                    adj2U (Int.toNat (q1.1 + 6)) (Int.toNat (q1.2 + 7))
                          (Int.toNat (r3.1 + 6)) (Int.toNat (r3.2 + 7)))
      · rfl
      · simp only [Bool.true_and]
        have h01p : Adj2 (0, 0) r3 ∨ Adj2 q1 r3 := by
          rw [Bool.or_eq_true] at ha01
          rcases ha01 with h | h <;> unfold adj2U at h <;>
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
          · left; unfold Adj2; omega
          · right; unfold Adj2; omega
        have hle := hle23 h01p
        unfold Nat.blt
        cases hb : Nat.ble (Int.toNat (r3.2 + 7) * 16 + Int.toNat (r3.1 + 6) + 1)
                           (Int.toNat (r2.2 + 7) * 16 + Int.toNat (r2.1 + 6))
        · rfl
        · rw [Nat.ble_eq] at hb; omega
    rw [hnoskip] at h4; simp only [Bool.false_eq_true, ↓reduceIte] at h4
    have henc := encodesBox_of_coords_sp [(0, 0), q1, r2, r3] (by
      intro p hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> omega)
    have hb_eq : ([(0, 0), q1, r2, r3] : List Coord).foldl
        (fun acc p => acc ||| spBitU (Int.toNat (p.1 + 6)) (Int.toNat (p.2 + 7))) 0 =
        spBitU 6 7 ||| spBitU (Int.toNat (q1.1 + 6)) (Int.toNat (q1.2 + 7)) |||
        spBitU (Int.toNat (r2.1 + 6)) (Int.toNat (r2.2 + 7)) |||
        spBitU (Int.toNat (r3.1 + 6)) (Int.toNat (r3.2 + 7)) := by
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]; rfl
    rw [hb_eq] at henc
    exact settle_of_checkBitboardSettles henc h4
  by_cases hswap : (Adj2 (0, 0) q3 ∨ Adj2 q1 q3) ∧
      Int.toNat (q3.2 + 7) * 16 + Int.toNat (q3.1 + 6) <
      Int.toNat (q2.2 + 7) * 16 + Int.toNat (q2.1 + 6)
  · rw [gridOfCoords_congr (B := [(0, 0), q1, q3, q2]) (fun p => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)),
             fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))⟩)]
    exact hord q3 q2 hswap.1 (by rcases hq2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)) (fun _ => by omega)
  · exact hord q2 q3 hq2 hq3 (fun h01 => Nat.le_of_not_lt (fun hlt => hswap ⟨h01, hlt⟩))

/-- **主定理 3（全平面 `ℤ²` 上任意 `|L| ≤ 4` 有限构型终极周期-2 与灰烬完备分类）**：
    对 `ℤ²` 上任意至多 4 个活细胞的有限构型 `L`（无任何连通性、对称性或坐标范围限制）：
    1. `evolve (gridOfCoords L) 13 = evolve (gridOfCoords L) 11`（至多 11 步必锁死为周期-2）；
    2. `evolve (gridOfCoords L) 11` 精确平移等价于 10 种标准灰烬之一。 -/
theorem every_atMost4_settle_and_ash (L : List Coord) (hlen : L.length ≤ 4) :
    evolve (gridOfCoords L) 13 = evolve (gridOfCoords L) 11 ∧
    ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords L) 11 = translate v ash := by
  match L with
  | [] | [_] | [_, _] | [_, _, _] =>
    exact atMost3_settle_and_ash_at 11 (by omega) checkAll3ConnectedT11_ok _ (by simp)
  | [a, b, c, d] =>
    by_cases hab : a = b
    · subst hab
      rw [gridOfCoords_congr (B := [a, c, d]) (fun p => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
               fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))⟩)]
      exact atMost3_settle_and_ash_at 11 (by omega) checkAll3ConnectedT11_ok _ (by simp)
    by_cases hac : a = c
    · subst hac
      rw [gridOfCoords_congr (B := [a, b, d]) (fun p => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
               fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))⟩)]
      exact atMost3_settle_and_ash_at 11 (by omega) checkAll3ConnectedT11_ok _ (by simp)
    by_cases had : a = d
    · subst had
      rw [gridOfCoords_congr (B := [a, b, c]) (fun p => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h,
               fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))⟩)]
      exact atMost3_settle_and_ash_at 11 (by omega) checkAll3ConnectedT11_ok _ (by simp)
    have hreduce3 : ∀ (A : List Coord) (x : Coord),
        A.length ≤ 3 →
        (∀ p, p ∈ ([a, b, c, d] : List Coord) ↔ p ∈ A ++ [x]) →
        (∀ u ∈ A, ¬ Adj2 u x) →
        evolve (gridOfCoords [a, b, c, d]) 13 = evolve (gridOfCoords [a, b, c, d]) 11 ∧
        ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords [a, b, c, d]) 11 = translate v ash := by
      intro A x hAlen hperm hsep
      have hstep : step (gridOfCoords [a, b, c, d]) = step (gridOfCoords A) := by
        rw [gridOfCoords_congr hperm]
        exact step_disjoint_Linf3_absorb A [x] (fun u hu y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hsep u hu) (by simp)
      have hevEq : ∀ k ≥ 1, evolve (gridOfCoords [a, b, c, d]) k = evolve (gridOfCoords A) k := by
        intro k hk
        have hk' : k = 1 + (k - 1) := by omega
        rw [hk', ← evolve_add_sp, ← evolve_add_sp]
        change evolve (step (gridOfCoords [a, b, c, d])) (k - 1) = evolve (step (gridOfCoords A)) (k - 1)
        rw [hstep]
      rw [hevEq 13 (by omega), hevEq 11 (by omega)]
      exact atMost3_settle_and_ash_at 11 (by omega) checkAll3ConnectedT11_ok A hAlen
    have hcut22 : ∀ (p0 p1 r0 r1 : Coord),
        (∀ p, p ∈ ([a, b, c, d] : List Coord) ↔ p ∈ ([p0, p1] ++ [r0, r1])) →
        ¬ Adj2 p0 r0 → ¬ Adj2 p0 r1 → ¬ Adj2 p1 r0 → ¬ Adj2 p1 r1 →
        evolve (gridOfCoords [a, b, c, d]) 13 = evolve (gridOfCoords [a, b, c, d]) 11 ∧
        ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords [a, b, c, d]) 11 = translate v ash := by
      intro p0 p1 r0 r1 hperm h00 h01 h10 h11
      have hstep : step (gridOfCoords [a, b, c, d]) = vacuumGrid := by
        rw [gridOfCoords_congr hperm]
        have := step_disjoint_Linf3_absorb [p0, p1] [r0, r1] (by
          intro u hu y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hy
          rcases hu with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption) (by simp)
        exact this.trans (atMost2_dies_step1 [p0, p1] (by simp))
      exact vacuum_settle_and_ash 11 hstep (by omega)
    have hbfs4 : ∀ (q0 q1 r s : Coord),
        (∀ p, p ∈ ([a, b, c, d] : List Coord) ↔ p ∈ ([q0, q1, r, s] : List Coord)) →
        q0 ≠ q1 → Adj2 q0 q1 →
        evolve (gridOfCoords [a, b, c, d]) 13 = evolve (gridOfCoords [a, b, c, d]) 11 ∧
        ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords [a, b, c, d]) 11 = translate v ash := by
      intro q0 q1 r s hperm hne01 h01
      have hrun : ∀ (q2 q3 : Coord),
          (∀ p, p ∈ ([a, b, c, d] : List Coord) ↔ p ∈ ([q0, q1, q2, q3] : List Coord)) →
          (Adj2 q0 q2 ∨ Adj2 q1 q2) →
          evolve (gridOfCoords [a, b, c, d]) 13 = evolve (gridOfCoords [a, b, c, d]) 11 ∧
          ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords [a, b, c, d]) 11 = translate v ash := by
        intro q2 q3 hperm2 h012
        by_cases h3 : Adj2 q0 q3 ∨ Adj2 q1 q3 ∨ Adj2 q2 q3
        · rw [gridOfCoords_congr hperm2]
          have hsub_ne : coordSub q1 q0 ≠ (0, 0) := by
            intro heq; apply hne01
            rcases q0 with ⟨x0, y0⟩; rcases q1 with ⟨x1, y1⟩
            simp only [coordSub, Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega)
          rcases exists_sym8_wedge (coordSub q1 q0) (by unfold Adj2 at h01; unfold coordSub; omega)
              (by unfold Adj2 at h01; unfold coordSub; omega) (by unfold Adj2 at h01; unfold coordSub; omega)
              (by unfold Adj2 at h01; unfold coordSub; omega) hsub_ne with ⟨sym, hsym_wedge⟩
          apply pullback_settle_and_ash [q0, q1, q2, q3] q0 sym 11
          have hq0_zero : sym8Apply sym (coordSub q0 q0) = (0, 0) := by
            have : coordSub q0 q0 = (0, 0) := by rcases q0 with ⟨x, y⟩; simp [coordSub]
            rw [this, sym8Apply_zero]
          simp only [List.map_cons, List.map_nil, hq0_zero]
          have h012' : Adj2 (0, 0) (sym8Apply sym (coordSub q2 q0)) ∨
                       Adj2 (sym8Apply sym (coordSub q1 q0)) (sym8Apply sym (coordSub q2 q0)) := by
            rcases h012 with h | h
            · left; simpa [hq0_zero] using adj2_translate_sym8 q0 sym h
            · right; exact adj2_translate_sym8 q0 sym h
          have h3' : Adj2 (0, 0) (sym8Apply sym (coordSub q3 q0)) ∨
                     Adj2 (sym8Apply sym (coordSub q1 q0)) (sym8Apply sym (coordSub q3 q0)) ∨
                     Adj2 (sym8Apply sym (coordSub q2 q0)) (sym8Apply sym (coordSub q3 q0)) := by
            rcases h3 with h | h | h
            · left; simpa [hq0_zero] using adj2_translate_sym8 q0 sym h
            · right; left; exact adj2_translate_sym8 q0 sym h
            · right; right; exact adj2_translate_sym8 q0 sym h
          exact connected4_canonical_settle _ _ _ hsym_wedge h012' h3'
        · have h3a := not_or.mp h3
          have h3b := not_or.mp h3a.2
          exact hreduce3 [q0, q1, q2] q3 (by simp)
            (fun p => (hperm2 p).trans (by simp))
            (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl | rfl
                · exact h3a.1
                · exact h3b.1
                · exact h3b.2)
      by_cases hr : Adj2 q0 r ∨ Adj2 q1 r
      · exact hrun r s hperm hr
      · by_cases hs : Adj2 q0 s ∨ Adj2 q1 s
        · exact hrun s r (fun p => (hperm p).trans (by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)),
                   fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))⟩)) hs
        · have hr' := not_or.mp hr
          have hs' := not_or.mp hs
          exact hcut22 q0 q1 r s (fun p => (hperm p).trans (by simp)) hr'.1 hs'.1 hr'.2 hs'.2
    by_cases h1 : Adj2 a b
    · exact hbfs4 a b c d (fun _ => Iff.rfl) hab h1
    by_cases h2 : Adj2 a c
    · exact hbfs4 a c b d (fun p => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)),
               fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))⟩) hac h2
    by_cases h3 : Adj2 a d
    · exact hbfs4 a d b c (fun p => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inl h),
               fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))⟩) had h3
    exact hreduce3 [b, c, d] a (by simp) (fun p => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)),
               fun h => by rcases h with h|h|h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h⟩)
      (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact fun h => h1 (adj2_symm h)
          · exact fun h => h2 (adj2_symm h)
          · exact fun h => h3 (adj2_symm h))
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

/-- **推论 3A**：全平面 `ℤ²` 上任意至多 4 个活细胞的有限构型，必在 `t = 11` 步后进入周期-2 稳态。 -/
theorem every_atMost4_eventually_period2 (L : List Coord) (hlen : L.length ≤ 4) :
    evolve (gridOfCoords L) 13 = evolve (gridOfCoords L) 11 :=
  (every_atMost4_settle_and_ash L hlen).1

/-- **推论 3B**：全平面 `ℤ²` 上任意至多 4 个活细胞的有限构型，对一切 `t ≥ 11` 恒满足 `evolve G (t + 2) = evolve G t`。 -/
theorem every_atMost4_period2_ge11 (L : List Coord) (hlen : L.length ≤ 4) :
    ∀ t ≥ 11, evolve (gridOfCoords L) (t + 2) = evolve (gridOfCoords L) t :=
  evolve_period2_of_step (every_atMost4_eventually_period2 L hlen)

/-- **推论 3C**：全平面 `ℤ²` 上任意至多 4 个活细胞的有限构型，`evolve G 11` 必平移等价于 10 种标准灰烬之一。 -/
theorem every_atMost4_exact_ash_classification (L : List Coord) (hlen : L.length ≤ 4) :
    ∃ (v : Coord), ∃ ash ∈ allowedAsh10Grids, evolve (gridOfCoords L) 11 = translate v ash :=
  (every_atMost4_settle_and_ash L hlen).2

/-! ## 五、`|L| = 5` 精确锐度定理：5-细胞滑翔机（Glider）永不周期-2 且向无穷远逃逸 -/

/-- 标准 5-细胞滑翔机（Glider），朝 `(+1, +1)` 方向每 4 步平移 1 格。 -/
def glider5Coords : List Coord := [(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)]

def glider5Grid : Grid := gridOfCoords glider5Coords

private def glider5Bitboard : Nat :=
  spBitU 7 7 ||| spBitU 8 8 ||| spBitU 6 9 ||| spBitU 7 9 ||| spBitU 8 9

private def glider5ShiftedBitboard : Nat :=
  spBitU 8 8 ||| spBitU 9 9 ||| spBitU 7 10 ||| spBitU 8 10 ||| spBitU 9 10

private theorem glider5_swar4_ok : swarIter16 4 glider5Bitboard = some glider5ShiftedBitboard := rfl

theorem glider5_step4_translate :
    evolve glider5Grid 4 = translate (-1, -1) glider5Grid := by
  have henc0 : EncodesBox 16 16 (-6) (-7) glider5Grid glider5Bitboard :=
    encodesBox_of_coords_sp glider5Coords (by decide)
  have henc4 := swarIter16_sound 4 glider5Grid glider5Bitboard glider5ShiftedBitboard henc0 glider5_swar4_ok
  have hencT : EncodesBox 16 16 (-6) (-7) (translate (-1, -1) glider5Grid) glider5ShiftedBitboard := by
    have htr : translate (-1, -1) glider5Grid = gridOfCoords [(2, 1), (3, 2), (1, 3), (2, 3), (3, 3)] := by
      funext ⟨x, y⟩
      unfold translate glider5Grid gridOfCoords coordAdd glider5Coords
      apply decide_eq_decide.mpr
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor <;> intro h <;> rcases h with h | h | h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    rw [htr]
    exact encodesBox_of_coords_sp [(2, 1), (3, 2), (1, 3), (2, 3), (3, 3)] (by decide)
  exact encodesBox_eq_grid henc4 hencT

theorem glider5_evolve_4k :
    ∀ k : Nat, evolve glider5Grid (4 * k) = translate (-(k : Int), -(k : Int)) glider5Grid
  | 0 => by funext ⟨x, y⟩; simp [evolve, translate, coordAdd]
  | k + 1 => by
    have h4k : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [h4k, ← evolve_add_sp, glider5_evolve_4k k]
    funext ⟨x, y⟩
    rw [evolve_translate, glider5_step4_translate]
    unfold translate coordAdd; dsimp only
    congr 1; apply Prod.ext <;> omega

/-- **主定理 4（`|L| = 5` 精确锐度定理）**：5-细胞滑翔机具有严格 5 个活细胞，
    每 4 步向 `(+1, +1)` 净移动 1 格，故永不可能进入任何周期-2 稳态（证明 `|L| ≤ 4` 绝对尖锐！）。 -/
theorem glider5_escapes_sharp :
    glider5Coords.length = 5 ∧
    (∀ k : Nat, evolve glider5Grid (4 * k) ((k : Int) + 1, (k : Int)) = true) ∧
    (∀ T : Nat, evolve glider5Grid (T + 2) ≠ evolve glider5Grid T) := by
  have hlive : ∀ k : Nat, evolve glider5Grid (4 * k) ((k : Int) + 1, (k : Int)) = true := by
    intro k
    rw [glider5_evolve_4k k]
    unfold translate coordAdd glider5Grid gridOfCoords glider5Coords
    have heq : ((k : Int) + 1 + -(k : Int), (k : Int) + -(k : Int)) = (1, 0) := Prod.ext (by omega) (by omega)
    rw [heq]; decide
  refine ⟨rfl, hlive, ?_⟩
  intro T hper
  have hge := evolve_period2_of_step hper
  have heven_eq : evolve glider5Grid (4 * (T + 4)) = evolve glider5Grid (4 * (T + 1)) := by
    have h1 : ∀ t ≥ T, ∀ m : Nat, evolve glider5Grid (t + 2 * m) = evolve glider5Grid t := by
      intro t ht m
      induction m with
      | zero => simp
      | succ m' ih =>
        have : t + 2 * (m' + 1) = (t + 2 * m') + 2 := by omega
        rw [this, hge (t + 2 * m') (by omega), ih]
    have h4eq : 4 * (T + 4) = 4 * (T + 1) + 2 * 6 := by omega
    rw [h4eq]
    exact h1 (4 * (T + 1)) (by omega) 6
  have hpt_true := hlive (T + 4)
  rw [heven_eq, glider5_evolve_4k (T + 1)] at hpt_true
  unfold translate coordAdd glider5Grid gridOfCoords glider5Coords at hpt_true
  have hcoord : (((T + 4 : Nat) : Int) + 1 + -((T + 1 : Nat) : Int),
                 ((T + 4 : Nat) : Int) + -((T + 1 : Nat) : Int)) = (4, 3) :=
    Prod.ext (by omega) (by omega)
  rw [hcoord] at hpt_true
  exact absurd hpt_true (by decide)

end IceNineLife
