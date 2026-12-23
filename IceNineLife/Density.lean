/-
  IceNineLife/Density.lean

  二维格点 ℤ² 上的有限正方形盒计数与渐近零密度 / 正下密度理论。
  全程仅使用 Lean 4 核心库的整数与有限列表组合论证，不依赖外部数学库。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Tiling

namespace IceNineLife

/-- 单射映射保持列表无重复性（纯 Lean 4 核心证明）。 -/
private theorem nodup_map {α β : Type} {f : α → β} {L : List α}
    (hf : ∀ a b, f a = f b → a = b) (hL : L.Nodup) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hL
    rcases hL with ⟨hnotmem, has⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih has⟩
    rintro ⟨b, hb, hfab⟩
    have heq : b = a := hf b a hfab
    subst heq
    exact hnotmem hb

/-- 生成闭整数区间 `[-N, N]` 的全部 `2 * N + 1` 个整数列表。 -/
def intRange (N : Nat) : List Int :=
  (List.range (2 * N + 1)).map (fun i : Nat => (i : Int) - (N : Int))

theorem intRange_length (N : Nat) : (intRange N).length = 2 * N + 1 := by
  simp [intRange]

theorem mem_intRange_iff (N : Nat) (z : Int) :
    z ∈ intRange N ↔ -(N : Int) ≤ z ∧ z ≤ (N : Int) := by
  simp only [intRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨(z + (N : Int)).toNat, ?_, ?_⟩ <;> omega

theorem intRange_nodup (N : Nat) : (intRange N).Nodup := by
  unfold intRange
  apply nodup_map _ List.nodup_range
  intro a b hab
  omega

/-- 生成正方形盒 `[-N, N] × [-N, N]` 内的全部 `(2 * N + 1)²` 个格点坐标。 -/
def boxCoords (N : Nat) : List Coord :=
  (intRange N).flatMap (fun x => (intRange N).map (fun y => (x, y)))

private theorem flatMap_const_length {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

theorem boxCoords_length (N : Nat) :
    (boxCoords N).length = (2 * N + 1) * (2 * N + 1) := by
  unfold boxCoords
  rw [flatMap_const_length (intRange N) _ (2 * N + 1)]
  · rw [intRange_length]
  · intro x
    simp [intRange_length]

theorem mem_boxCoords_iff (N : Nat) (p : Coord) :
    p ∈ boxCoords N ↔ InBox N p := by
  rcases p with ⟨px, py⟩
  simp only [boxCoords, List.mem_flatMap, List.mem_map, mem_intRange_iff, InBox, Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, y, ⟨hy1, hy2⟩, h1, h2⟩
    subst h1; subst h2
    exact ⟨hx1, hx2, hy1, hy2⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    exact ⟨px, ⟨hx1, hx2⟩, py, ⟨hy1, hy2⟩, rfl, rfl⟩

private theorem nodup_product (xs ys : List Int) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun x => ys.map (fun y => (x, y)))).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hx
    rcases hx with ⟨hnotmem, has⟩
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih has, ?_⟩
    · apply nodup_map _ hy
      intro y₁ y₂ h
      cases h
      rfl
    · intro p hp₁ q hp₂ hEq
      subst hEq
      simp only [List.mem_map] at hp₁
      simp only [List.mem_flatMap, List.mem_map] at hp₂
      rcases hp₁ with ⟨y₁, _, rfl⟩
      rcases hp₂ with ⟨x₂, hx₂, y₂, _, hpair⟩
      cases hpair
      exact hnotmem hx₂

theorem boxCoords_nodup (N : Nat) : (boxCoords N).Nodup :=
  nodup_product (intRange N) (intRange N) (intRange_nodup N) (intRange_nodup N)

section ClassicalCount
open Classical

/-- 统计有限列表 `L` 中满足谓词 `P` 的元素个数。 -/
noncomputable def countList (P : Coord → Prop) : List Coord → Nat
  | [] => 0
  | p :: ps => (if P p then 1 else 0) + countList P ps

theorem countList_le_length (P : Coord → Prop) (L : List Coord) :
    countList P L ≤ L.length := by
  induction L with
  | nil => simp [countList]
  | cons p ps ih =>
    simp only [countList, List.length_cons]
    by_cases h : P p <;> simp [h] <;> omega

theorem countList_mono {P Q : Coord → Prop} {L : List Coord}
    (h : ∀ p ∈ L, P p → Q p) :
    countList P L ≤ countList Q L := by
  induction L with
  | nil => simp [countList]
  | cons p ps ih =>
    simp only [countList]
    have hrest : countList P ps ≤ countList Q ps :=
      ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    by_cases hp : P p
    · have hq : Q p := h p (List.mem_cons_self ..) hp
      simp [hp, hq]
      omega
    · by_cases hq : Q p <;> simp [hp, hq] <;> omega

theorem countList_union_le (P Q : Coord → Prop) (L : List Coord) :
    countList (fun p => P p ∨ Q p) L ≤ countList P L + countList Q L := by
  induction L with
  | nil => simp [countList]
  | cons p ps ih =>
    simp only [countList]
    by_cases hp : P p <;> by_cases hq : Q p <;> simp [hp, hq] <;> omega

theorem countList_false (L : List Coord) :
    countList (fun _ => False) L = 0 := by
  induction L with
  | nil => rfl
  | cons p ps ih => simp [countList, ih]

theorem countList_lt_length_exists {P : Coord → Prop} {L : List Coord}
    (hlt : countList P L < L.length) :
    ∃ p ∈ L, ¬ P p := by
  induction L with
  | nil =>
    simp [countList] at hlt
  | cons p ps ih =>
    by_cases hp : P p
    · simp only [countList, hp, ↓reduceIte, List.length_cons] at hlt
      rcases ih (by omega) with ⟨q, hq, hnq⟩
      exact ⟨q, List.mem_cons_of_mem p hq, hnq⟩
    · exact ⟨p, List.mem_cons_self .., hp⟩

theorem countList_pos_exists {P : Coord → Prop} {L : List Coord}
    (hpos : 0 < countList P L) :
    ∃ p ∈ L, P p := by
  induction L with
  | nil =>
    simp [countList] at hpos
  | cons p ps ih =>
    by_cases hp : P p
    · exact ⟨p, List.mem_cons_self .., hp⟩
    · simp only [countList, hp, ↓reduceIte, Nat.zero_add] at hpos
      rcases ih hpos with ⟨q, hq, hPq⟩
      exact ⟨q, List.mem_cons_of_mem p hq, hPq⟩

theorem countList_map_eq (P : Coord → Prop) (f : Coord → Coord) (L : List Coord) :
    countList P (L.map f) = countList (fun p => P (f p)) L := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, countList, ih]

private theorem countList_erase (P : Coord → Prop) (a : Coord) :
    ∀ B : List Coord, a ∈ B →
      countList P B = (if P a then 1 else 0) + countList P (B.erase a) := by
  intro B
  induction B with
  | nil =>
    intro h
    cases h
  | cons b bs ih =>
    intro hmem
    by_cases hab : b == a
    · have heq : b = a := beq_iff_eq.mp hab
      subst heq
      simp only [List.erase_cons_head, countList]
    · have hne : b ≠ a := fun h => hab (beq_iff_eq.mpr h)
      have ha_bs : a ∈ bs := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h
        · exact False.elim (hne rfl)
        · exact h
      have herase : (b :: bs).erase a = b :: bs.erase a := by
        simp [hab]
      rw [herase]
      simp only [countList]
      rw [ih ha_bs]
      omega

theorem countList_le_of_subset (P : Coord → Prop) :
    ∀ A B : List Coord, A.Nodup → (∀ x ∈ A, x ∈ B) →
      countList P A ≤ countList P B := by
  intro A
  induction A with
  | nil =>
    intro B _ _
    exact Nat.zero_le _
  | cons a as ih =>
    intro B hnodup hsub
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hanotmem, has⟩
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    rw [countList_erase P a B haB]
    simp only [countList]
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hanotmem (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have hrest := ih (B.erase a) has hsub'
    omega

/-- 统计谓词 `P` 在正方形盒 `[-N, N]²` 中成立的格点数量。 -/
noncomputable def countInBox (P : Coord → Prop) (N : Nat) : Nat :=
  countList P (boxCoords N)

theorem countInBox_mono {P Q : Coord → Prop} (h : ∀ p, P p → Q p) (N : Nat) :
    countInBox P N ≤ countInBox Q N :=
  countList_mono (fun p _ hp => h p hp)

theorem countInBox_union_le (P Q : Coord → Prop) (N : Nat) :
    countInBox (fun p => P p ∨ Q p) N ≤ countInBox P N + countInBox Q N :=
  countList_union_le P Q (boxCoords N)

/-- 平移下的盒计数上界：若 `w ∈ [-D, D]²`，则 `p ↦ p + w` 将 `[-N, N]²` 单射映入 `[-(N+D), N+D]²`。 -/
theorem countInBox_translate_le (P : Coord → Prop) (w : Coord) (D N : Nat)
    (hw : InBox D w) :
    countInBox (fun p => P (coordAdd p w)) N ≤ countInBox P (N + D) := by
  unfold countInBox
  rw [← countList_map_eq P (fun p => coordAdd p w) (boxCoords N)]
  apply countList_le_of_subset
  · apply nodup_map _ (boxCoords_nodup N)
    intro p q hpq
    rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩; rcases w with ⟨wx, wy⟩
    simp only [coordAdd, Prod.mk.injEq] at hpq
    apply Prod.ext <;> dsimp only <;> omega
  · intro z hz
    simp only [List.mem_map] at hz
    rcases hz with ⟨p, hp, rfl⟩
    rw [mem_boxCoords_iff] at hp ⊢
    rcases hp with ⟨hx1, hx2, hy1, hy2⟩
    rcases hw with ⟨wx1, wx2, wy1, wy2⟩
    simp only [InBox, coordAdd]
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- D₄ 对称变换保持正方形盒 `[-N, N]²` 不变，因此盒计数满足上界不等式。 -/
theorem countInBox_d4_le (P : Coord → Prop) (g : D4) (N : Nat) :
    countInBox (fun p => P (g.apply p)) N ≤ countInBox P N := by
  unfold countInBox
  rw [← countList_map_eq P g.apply (boxCoords N)]
  apply countList_le_of_subset
  · apply nodup_map _ (boxCoords_nodup N)
    intro p q hpq
    have := congrArg g.inv.apply hpq
    rw [D4.apply_inv_left, D4.apply_inv_left] at this
    exact this
  · intro z hz
    simp only [List.mem_map] at hz
    rcases hz with ⟨p, hp, rfl⟩
    rw [mem_boxCoords_iff] at hp ⊢
    rcases p with ⟨px, py⟩
    rcases hp with ⟨hx1, hx2, hy1, hy2⟩
    cases g <;> simp only [D4.apply, InBox] <;> refine ⟨by omega, by omega, by omega, by omega⟩

/-- 集合 `E ⊆ ℤ²` 具有渐近密度 0：
    对任意正整数 `k`，当盒子半径 `N` 足够大时，`E` 在 `[-N, N]²` 中的占比不超过 `1/k`。 -/
def HasZeroDensity (E : Coord → Prop) : Prop :=
  ∀ k : Nat, k > 0 → ∃ N₀ : Nat, ∀ N : Nat, N ≥ N₀ →
    k * countInBox E N ≤ (2 * N + 1) * (2 * N + 1)

/-- 集合 `P ⊆ ℤ²` 具有严格正下密度：
    存在正整数 `k` 与阈值 `N₀`，使得对所有 `N ≥ N₀`，`P` 在 `[-N, N]²` 中的占比至少为 `1/k`。 -/
def HasPositiveLowerDensity (P : Coord → Prop) : Prop :=
  ∃ (k : Nat) (N₀ : Nat), k > 0 ∧ ∀ N : Nat, N ≥ N₀ →
    (2 * N + 1) * (2 * N + 1) ≤ k * countInBox P N

theorem hasZeroDensity_false : HasZeroDensity (fun _ => False) := by
  intro k _
  refine ⟨0, ?_⟩
  intro N _
  simp [countInBox, countList_false]

theorem hasZeroDensity_mono {E₁ E₂ : Coord → Prop}
    (h : ∀ p, E₁ p → E₂ p) (h₂ : HasZeroDensity E₂) :
    HasZeroDensity E₁ := by
  intro k hk
  rcases h₂ k hk with ⟨N₀, hN₀⟩
  refine ⟨N₀, ?_⟩
  intro N hN
  have hle : countInBox E₁ N ≤ countInBox E₂ N := countInBox_mono h N
  have hmul : k * countInBox E₁ N ≤ k * countInBox E₂ N := Nat.mul_le_mul_left k hle
  exact Nat.le_trans hmul (hN₀ N hN)

theorem hasZeroDensity_union {E₁ E₂ : Coord → Prop}
    (h₁ : HasZeroDensity E₁) (h₂ : HasZeroDensity E₂) :
    HasZeroDensity (fun p => E₁ p ∨ E₂ p) := by
  intro k hk
  rcases h₁ (2 * k) (by omega) with ⟨N₁, hN₁⟩
  rcases h₂ (2 * k) (by omega) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN
  have hle := countInBox_union_le E₁ E₂ N
  have hb1 := hN₁ N (by omega)
  have hb2 := hN₂ N (by omega)
  have hmul : 2 * (k * countInBox (fun p => E₁ p ∨ E₂ p) N) ≤
      2 * ((2 * N + 1) * (2 * N + 1)) := by
    calc 2 * (k * countInBox (fun p => E₁ p ∨ E₂ p) N)
        ≤ 2 * (k * (countInBox E₁ N + countInBox E₂ N)) := by
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k hle)
      _ = (2 * k) * countInBox E₁ N + (2 * k) * countInBox E₂ N := by
          rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ (2 * N + 1) * (2 * N + 1) + (2 * N + 1) * (2 * N + 1) := Nat.add_le_add hb1 hb2
      _ = 2 * ((2 * N + 1) * (2 * N + 1)) := by omega
  omega

/-- 零密度集合在任意平移下仍为零密度。 -/
theorem hasZeroDensity_translate (w : Coord) {E : Coord → Prop}
    (hE : HasZeroDensity E) :
    HasZeroDensity (fun p => E (coordAdd p w)) := by
  let D : Nat := max w.1.natAbs w.2.natAbs
  have hw : InBox D w := by
    simp only [InBox, D]
    refine ⟨by omega, by omega, by omega, by omega⟩
  intro k hk
  rcases hE (4 * k) (by omega) with ⟨N₀, hN₀⟩
  refine ⟨max N₀ D, ?_⟩
  intro N hN
  have hle := countInBox_translate_le E w D N hw
  have hb := hN₀ (N + D) (by omega)
  have hside : 2 * (N + D) + 1 ≤ 2 * (2 * N + 1) := by omega
  have hsq : (2 * (N + D) + 1) * (2 * (N + D) + 1) ≤
      (2 * (2 * N + 1)) * (2 * (2 * N + 1)) := Nat.mul_le_mul hside hside
  have h4 : (2 * (2 * N + 1)) * (2 * (2 * N + 1)) = 4 * ((2 * N + 1) * (2 * N + 1)) := by
    have h1 : (2 * (2 * N + 1)) * (2 * (2 * N + 1)) =
        2 * ((2 * N + 1) * (2 * (2 * N + 1))) := Nat.mul_assoc 2 (2 * N + 1) _
    have h2 : (2 * N + 1) * (2 * (2 * N + 1)) =
        2 * ((2 * N + 1) * (2 * N + 1)) := by
      rw [Nat.mul_left_comm]
    rw [h1, h2, ← Nat.mul_assoc]
  have hcomb : 4 * (k * countInBox (fun p => E (coordAdd p w)) N) ≤
      4 * ((2 * N + 1) * (2 * N + 1)) := by
    calc 4 * (k * countInBox (fun p => E (coordAdd p w)) N)
        = (4 * k) * countInBox (fun p => E (coordAdd p w)) N := (Nat.mul_assoc 4 k _).symm
      _ ≤ (4 * k) * countInBox E (N + D) := Nat.mul_le_mul_left (4 * k) hle
      _ ≤ (2 * (N + D) + 1) * (2 * (N + D) + 1) := hb
      _ ≤ (2 * (2 * N + 1)) * (2 * (2 * N + 1)) := hsq
      _ = 4 * ((2 * N + 1) * (2 * N + 1)) := h4
  omega

/-- 零密度集合在任意 D₄ 对称变换下仍为零密度。 -/
theorem hasZeroDensity_d4 (g : D4) {E : Coord → Prop}
    (hE : HasZeroDensity E) :
    HasZeroDensity (fun p => E (g.apply p)) := by
  intro k hk
  rcases hE k hk with ⟨N₀, hN₀⟩
  refine ⟨N₀, ?_⟩
  intro N hN
  have hle := countInBox_d4_le E g N
  exact Nat.le_trans (Nat.mul_le_mul_left k hle) (hN₀ N hN)

/-- 零密度集合在仿射刚体逆变换 `y ↦ g⁻¹(y - v)` 下仍为零密度。 -/
theorem hasZeroDensity_affine_preimage (g : D4) (v : Coord) {E : Coord → Prop}
    (hE : HasZeroDensity E) :
    HasZeroDensity (fun y => E (g.inv.apply (coordSub y v))) := by
  have h1 : HasZeroDensity (fun z => E (g.inv.apply z)) := hasZeroDensity_d4 g.inv hE
  have h2 : HasZeroDensity (fun y => E (g.inv.apply (coordAdd y (coordNeg v)))) :=
    hasZeroDensity_translate (coordNeg v) h1
  apply hasZeroDensity_mono _ h2
  intro y hy
  have heq : coordAdd y (coordNeg v) = coordSub y v := by
    rcases y with ⟨yx, yy⟩; rcases v with ⟨vx, vy⟩
    apply Prod.ext <;> dsimp only [coordAdd, coordNeg, coordSub] <;> omega
  rw [heq]
  exact hy

/-- 有限个平移拷贝的并集保持零密度性。 -/
theorem hasZeroDensity_finTranslateUnion {E : Coord → Prop} (hE : HasZeroDensity E) :
    ∀ S : List Coord, HasZeroDensity (fun p => ∃ d ∈ S, E (coordAdd p d)) := by
  intro S
  induction S with
  | nil =>
    apply hasZeroDensity_mono _ hasZeroDensity_false
    intro p ⟨d, hd, _⟩
    cases hd
  | cons d ds ih =>
    have hhead : HasZeroDensity (fun p => E (coordAdd p d)) := hasZeroDensity_translate d hE
    have hunion := hasZeroDensity_union hhead ih
    apply hasZeroDensity_mono _ hunion
    intro p ⟨q, hq, hEq⟩
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact Or.inl hEq
    · exact Or.inr ⟨q, hmem, hEq⟩

/-- **核心抽屉引理（零密度必含任意大洁净方框）**：
    若坏点集合 `E ⊆ ℤ²` 的渐近密度为 0，则对任意给定半径 `K : Nat`，
    必存在中心 `x₀ ∈ ℤ²`，使得整个 `(2K+1) × (2K+1)` 方框 `x₀ + [-K, K]²` 完全不含 `E` 中的点。 -/
theorem zeroDensity_has_clean_box {E : Coord → Prop} (hE : HasZeroDensity E) (K : Nat) :
    ∃ x₀ : Coord, ∀ δ : Coord, InBox K δ → ¬ E (coordAdd x₀ δ) := by
  let BadCenter : Coord → Prop := fun p => ∃ δ ∈ boxCoords K, E (coordAdd p δ)
  have hBad : HasZeroDensity BadCenter := hasZeroDensity_finTranslateUnion hE (boxCoords K)
  rcases hBad 2 (by omega) with ⟨N, hN⟩
  have hbound : 2 * countInBox BadCenter N ≤ (2 * N + 1) * (2 * N + 1) := hN N (Nat.le_refl N)
  have hpos : 0 < (2 * N + 1) * (2 * N + 1) := Nat.mul_pos (by omega) (by omega)
  have hlt : countList BadCenter (boxCoords N) < (boxCoords N).length := by
    rw [boxCoords_length]
    unfold countInBox at hbound
    omega
  rcases countList_lt_length_exists hlt with ⟨x₀, _, hclean⟩
  refine ⟨x₀, ?_⟩
  intro δ hδ hEδ
  exact hclean ⟨δ, (mem_boxCoords_iff K δ).mpr hδ, hEδ⟩

/-- 正下密度集合不可能是零密度集合。 -/
theorem not_hasZeroDensity_of_positiveLowerDensity {P : Coord → Prop}
    (hpos : HasPositiveLowerDensity P) :
    ¬ HasZeroDensity P := by
  intro hzero
  rcases hpos with ⟨k, N₁, hk, hN₁⟩
  rcases hzero (k + 1) (by omega) with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have hb1 : (2 * N + 1) * (2 * N + 1) ≤ k * countInBox P N := hN₁ N (by omega)
  have hb2 : (k + 1) * countInBox P N ≤ (2 * N + 1) * (2 * N + 1) := hN₂ N (by omega)
  have harea : 0 < (2 * N + 1) * (2 * N + 1) := Nat.mul_pos (by omega) (by omega)
  have hmul : (k + 1) * countInBox P N = k * countInBox P N + countInBox P N := by
    rw [Nat.add_mul, Nat.one_mul]
  have hc0 : countInBox P N = 0 := by omega
  rw [hc0, Nat.mul_zero] at hb1
  omega

/-- 正下密度集合必然非空（至少包含一个坐标）。 -/
theorem positiveLowerDensity_nonempty {P : Coord → Prop}
    (hpos : HasPositiveLowerDensity P) :
    ∃ p : Coord, P p := by
  rcases hpos with ⟨k, N₀, _, hN₀⟩
  have hb : (2 * N₀ + 1) * (2 * N₀ + 1) ≤ k * countInBox P N₀ := hN₀ N₀ (Nat.le_refl N₀)
  have harea : 0 < (2 * N₀ + 1) * (2 * N₀ + 1) := Nat.mul_pos (by omega) (by omega)
  have hcpos : 0 < countInBox P N₀ := by
    cases h : countInBox P N₀ with
    | zero =>
      rw [h, Nat.mul_zero] at hb
      omega
    | succ m =>
      omega
  rcases countList_pos_exists hcpos with ⟨p, _, hPp⟩
  exact ⟨p, hPp⟩

end ClassicalCount
end IceNineLife
