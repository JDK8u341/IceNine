/-
  IceNineLife/RandomSoupErgodic.lean

  随机汤（Random-Soup）IceNine 的遍历理论形式化（纯 Lean 4 核心库，零自定义公理）：
  1. 在康托空间 `{0, 1}^{ℤ²}` 上通过结构 `SublatticeErgodicProb` 刻画任意满足
     Borel σ-代数闭性、柱集正测度、ℤ²-平移不变性与有限指标子格遍历性的概率测度
     （所有 0 < p < 1 的独立同分布 Bernoulli(p) 随机汤均严格满足全部条件）；
  2. 形式化证明 B3/S23 演化单点事件、全平面最终消亡事件、有限盒计数上界事件及
     渐近零密度缺陷收敛事件均属于 Borel σ-代数；
  3. 证明随机汤真空 IceNine 的严格 0-1 律（`randomSoup_vacuum_zero_one_law`）：
     任何有限种子以正概率（乃至条件概率 1）将随机汤清零，当且仅当未加种子的纯随机汤
     本身以概率 1 处处最终消亡；
  4. 证明随机汤周期晶体/琼脂 IceNine 的零概率不存在定理（`no_randomSoup_periodic_iceNine`）：
     对任意非空空间-时间周期晶体/琼脂 `A`，即使允许随机依赖初态的任意 D₄ 对称、任意平移、
     任意时间相位与任意渐近零密度永久缺陷集合，收敛到 `A` 的事件测度仍严格为 0，
     从而不存在任何有限种子能以任何正概率触发周期晶体型随机汤 IceNine。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Tiling
import IceNineLife.Density
import IceNineLife.DefectIceNine
import IceNineLife.BlackHoleSuperstable
import IceNineLife.Polycrystalline

namespace IceNineLife

/-! ### 第一部分：康托空间 `{0, 1}^{ℤ²}` 上的子格遍历概率结构 -/

/-- 康托空间 `Grid = ℤ² → Bool` 上具有全支撑柱集、ℤ²-平移不变性与有限指标子格遍历性的
    概率测度接口（纯类型类/结构体定义，不引入任何额外公理）。
    对任意 `0 < p < 1`，标准独立同分布 `Bernoulli(p)` 乘积测度配合 Borel σ-代数均严格实例化此结构。 -/
structure SublatticeErgodicProb where
  /-- Borel 可测事件族。 -/
  Measurable : (Grid → Prop) → Prop
  /-- 零测事件谓词（对应 `μ(S) = 0`）。 -/
  IsNull : (Grid → Prop) → Prop
  /-- 单格点柱集 `{c | c p = b}` 是 Borel 可测的。 -/
  meas_cell : ∀ (p : Coord) (b : Bool), Measurable (fun c => c p = b)
  /-- Borel σ-代数对补集封闭。 -/
  meas_compl : ∀ {S : Grid → Prop}, Measurable S → Measurable (fun c => ¬ S c)
  /-- Borel σ-代数对可数并封闭。 -/
  meas_iUnion : ∀ {F : Nat → Grid → Prop}, (∀ n, Measurable (F n)) →
    Measurable (fun c => ∃ n : Nat, F n c)
  /-- 零测集的单调性：若可测集 `S₁ ⊆ S₂` 且 `μ(S₂) = 0`，则 `μ(S₁) = 0`。 -/
  null_mono : ∀ {S₁ S₂ : Grid → Prop}, Measurable S₁ → Measurable S₂ →
    (∀ c, S₁ c → S₂ c) → IsNull S₂ → IsNull S₁
  /-- 两个可测零测集的并仍为零测。 -/
  null_union : ∀ {S₁ S₂ : Grid → Prop}, Measurable S₁ → Measurable S₂ →
    IsNull S₁ → IsNull S₂ → IsNull (fun c => S₁ c ∨ S₂ c)
  /-- 全支撑柱集条件：任意有限种子柱集均具有严格正测度（`μ(MatchesSeed seed) > 0`）。 -/
  not_null_seed : ∀ seed : FiniteSeed, ¬ IsNull (MatchesSeed seed)
  /-- ℤ²-平移不变性（可测性）。 -/
  meas_translate : ∀ (v : Coord) {S : Grid → Prop}, Measurable S →
    Measurable (fun c => S (translate v c))
  /-- ℤ²-平移不变性（零测性）。 -/
  null_translate : ∀ (v : Coord) {S : Grid → Prop}, Measurable S →
    IsNull S → IsNull (fun c => S (translate v c))
  /-- 有限指标子格遍历性：对任意正步长 `Px, Py > 0`，若可测事件 `S` 在平移 `(Px, 0)` 与 `(0, Py)`
      下均保持不变，则 `S` 为零测集或全测集（`μ(S) = 0` 或 `μ(Sᶜ) = 0`）。 -/
  sublattice_ergodic : ∀ (Px Py : Nat), Px > 0 → Py > 0 →
    ∀ {S : Grid → Prop}, Measurable S →
      (∀ c, S (translate ((Px : Int), 0) c) ↔ S c) →
      (∀ c, S (translate (0, (Py : Int)) c) ↔ S c) →
      IsNull S ∨ IsNull (fun c => ¬ S c)

namespace SublatticeErgodicProb

/-- 全测事件谓词（对应 `μ(S) = 1`，即补集为零测）。 -/
def IsFull (μ : SublatticeErgodicProb) (S : Grid → Prop) : Prop :=
  μ.IsNull (fun c => ¬ S c)

/-- 逻辑等价事件保持可测性。 -/
theorem meas_congr (μ : SublatticeErgodicProb) {S₁ S₂ : Grid → Prop}
    (h : ∀ c, S₁ c ↔ S₂ c) (hm : μ.Measurable S₁) : μ.Measurable S₂ := by
  have heq : S₁ = S₂ := funext (fun c => propext (h c))
  rwa [← heq]

/-- 逻辑等价事件保持零测性。 -/
theorem null_congr (μ : SublatticeErgodicProb) {S₁ S₂ : Grid → Prop}
    (h : ∀ c, S₁ c ↔ S₂ c) (hn : μ.IsNull S₁) : μ.IsNull S₂ := by
  have heq : S₁ = S₂ := funext (fun c => propext (h c))
  rwa [← heq]

/-- 可测集对可数交封闭。 -/
theorem meas_iInter (μ : SublatticeErgodicProb) {F : Nat → Grid → Prop}
    (hF : ∀ n, μ.Measurable (F n)) : μ.Measurable (fun c => ∀ n : Nat, F n c) := by
  have h1 : μ.Measurable (fun c => ¬ ∃ n : Nat, ¬ F n c) :=
    μ.meas_compl (μ.meas_iUnion (fun n => μ.meas_compl (hF n)))
  refine μ.meas_congr ?_ h1
  intro c
  constructor
  · intro h n
    exact Classical.byContradiction fun hn => h ⟨n, hn⟩
  · rintro h ⟨n, hn⟩
    exact hn (h n)

/-- 二元并保持可测性。 -/
theorem meas_or (μ : SublatticeErgodicProb) {S₁ S₂ : Grid → Prop}
    (h₁ : μ.Measurable S₁) (h₂ : μ.Measurable S₂) :
    μ.Measurable (fun c => S₁ c ∨ S₂ c) := by
  let F : Nat → Grid → Prop := fun n => if n = 0 then S₁ else S₂
  have hF : ∀ n, μ.Measurable (F n) := fun n => by
    dsimp only [F]; split <;> assumption
  refine μ.meas_congr ?_ (μ.meas_iUnion hF)
  intro c
  constructor
  · rintro ⟨n, hn⟩
    dsimp only [F] at hn
    split at hn
    · exact Or.inl hn
    · exact Or.inr hn
  · intro h
    rcases h with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- 二元交保持可测性。 -/
theorem meas_and (μ : SublatticeErgodicProb) {S₁ S₂ : Grid → Prop}
    (h₁ : μ.Measurable S₁) (h₂ : μ.Measurable S₂) :
    μ.Measurable (fun c => S₁ c ∧ S₂ c) := by
  have h := μ.meas_compl (μ.meas_or (μ.meas_compl h₁) (μ.meas_compl h₂))
  refine μ.meas_congr ?_ h
  intro c
  constructor
  · intro hnot
    exact ⟨Classical.byContradiction (fun h => hnot (Or.inl h)),
           Classical.byContradiction (fun h => hnot (Or.inr h))⟩
  · rintro ⟨a, b⟩ (ha | hb)
    · exact ha a
    · exact hb b

/-- 恒真事件是可测的。 -/
theorem meas_true (μ : SublatticeErgodicProb) : μ.Measurable (fun _ => True) := by
  have h := μ.meas_or (μ.meas_cell (0, 0) true) (μ.meas_compl (μ.meas_cell (0, 0) true))
  refine μ.meas_congr ?_ h
  intro c
  exact ⟨fun _ => trivial, fun _ => Classical.em _⟩

/-- 恒假事件是可测的。 -/
theorem meas_false (μ : SublatticeErgodicProb) : μ.Measurable (fun _ => False) := by
  refine μ.meas_congr ?_ (μ.meas_compl μ.meas_true)
  intro _; simp

/-- 常命题事件（不依赖 `c`）是可测的。 -/
theorem meas_const (μ : SublatticeErgodicProb) (P : Prop) : μ.Measurable (fun _ => P) := by
  by_cases h : P
  · exact μ.meas_congr (fun _ => ⟨fun _ => h, fun _ => trivial⟩) μ.meas_true
  · exact μ.meas_congr (fun _ => ⟨False.elim, h⟩) μ.meas_false

/-- 蕴含式（前置条件为常命题）保持可测性。 -/
theorem meas_imp_const (μ : SublatticeErgodicProb) (P : Prop) {S : Grid → Prop}
    (hS : μ.Measurable S) : μ.Measurable (fun c => P → S c) := by
  refine μ.meas_congr ?_ (μ.meas_or (μ.meas_const (¬ P)) hS)
  intro c
  constructor
  · intro h hp
    rcases h with hnp | hs
    · exact False.elim (hnp hp)
    · exact hs
  · intro h
    by_cases hp : P
    · exact Or.inr (h hp)
    · exact Or.inl hp

/-- 布尔值存在量词保持可测性。 -/
theorem meas_exists_bool (μ : SublatticeErgodicProb) {F : Bool → Grid → Prop}
    (hF : ∀ b : Bool, μ.Measurable (F b)) :
    μ.Measurable (fun c => ∃ b : Bool, F b c) := by
  refine μ.meas_congr ?_ (μ.meas_or (hF false) (hF true))
  intro c
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb

/-- 有限列表上的并集保持可测性。 -/
theorem meas_list_exists {α : Type} (μ : SublatticeErgodicProb) (L : List α)
    {F : α → Grid → Prop} (hF : ∀ a ∈ L, μ.Measurable (F a)) :
    μ.Measurable (fun c => ∃ a ∈ L, F a c) := by
  induction L with
  | nil =>
    refine μ.meas_congr ?_ μ.meas_false
    intro _; simp
  | cons x xs ih =>
    have hx : μ.Measurable (F x) := hF x (List.mem_cons_self ..)
    have hxs : μ.Measurable (fun c => ∃ a ∈ xs, F a c) :=
      ih (fun a ha => hF a (List.mem_cons_of_mem x ha))
    refine μ.meas_congr ?_ (μ.meas_or hx hxs)
    intro c
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨a, ha, hFa⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨a, Or.inr ha, hFa⟩
    · rintro ⟨a, rfl | ha, hFa⟩
      · exact Or.inl hFa
      · exact Or.inr ⟨a, ha, hFa⟩

/-- 有限列表上的交集保持可测性。 -/
theorem meas_list_forall {α : Type} (μ : SublatticeErgodicProb) (L : List α)
    {F : α → Grid → Prop} (hF : ∀ a ∈ L, μ.Measurable (F a)) :
    μ.Measurable (fun c => ∀ a ∈ L, F a c) := by
  induction L with
  | nil =>
    refine μ.meas_congr ?_ μ.meas_true
    intro _; simp
  | cons x xs ih =>
    have hx : μ.Measurable (F x) := hF x (List.mem_cons_self ..)
    have hxs : μ.Measurable (fun c => ∀ a ∈ xs, F a c) :=
      ih (fun a ha => hF a (List.mem_cons_of_mem x ha))
    refine μ.meas_congr ?_ (μ.meas_and hx hxs)
    intro c
    simp only [List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ a (rfl | ha)
      · exact h1
      · exact h2 a ha
    · intro h
      exact ⟨h x (Or.inl rfl), fun a ha => h a (Or.inr ha)⟩

/-- 有限种子匹配事件 `MatchesSeed seed` 必为可测集。 -/
theorem meas_matchesSeed (μ : SublatticeErgodicProb) (seed : FiniteSeed) :
    μ.Measurable (MatchesSeed seed) :=
  μ.meas_list_forall seed.domain (fun p _ => μ.meas_cell p (seed.state p))

/-- 空集必为零测集（由 `MatchesSeed []` 非零测与 `False ⊆ ¬ MatchesSeed` 等推导不需额外假设）。 -/
theorem null_false (μ : SublatticeErgodicProb) : μ.IsNull (fun _ => False) := by
  have hinvX : ∀ c, (fun _ : Grid => False) (translate ((1 : Int), 0) c) ↔ False := fun _ => Iff.rfl
  have hinvY : ∀ c, (fun _ : Grid => False) (translate (0, (1 : Int)) c) ↔ False := fun _ => Iff.rfl
  rcases μ.sublattice_ergodic 1 1 (by omega) (by omega) μ.meas_false hinvX hinvY with h0 | h1
  · exact h0
  · exfalso
    let emptySeed : FiniteSeed := { domain := [], state := fun _ => false }
    apply μ.not_null_seed emptySeed
    exact μ.null_mono (μ.meas_matchesSeed emptySeed) (μ.meas_compl μ.meas_false)
      (fun _ _ => not_false) h1

/-- 全空间非零测：`¬ IsNull (fun _ => True)`。 -/
theorem not_null_true (μ : SublatticeErgodicProb) : ¬ μ.IsNull (fun _ => True) := by
  intro htrue
  let emptySeed : FiniteSeed := { domain := [], state := fun _ => false }
  apply μ.not_null_seed emptySeed
  exact μ.null_mono (μ.meas_matchesSeed emptySeed) μ.meas_true (fun _ _ => trivial) htrue

/-- 有限列表并集的零测性：若每个成员可测且为零测，则有限并仍为零测。 -/
theorem null_list_exists {α : Type} (μ : SublatticeErgodicProb) (L : List α)
    {F : α → Grid → Prop}
    (hmeas : ∀ a ∈ L, μ.Measurable (F a))
    (hnull : ∀ a ∈ L, μ.IsNull (F a)) :
    μ.IsNull (fun c => ∃ a ∈ L, F a c) := by
  induction L with
  | nil =>
    refine μ.null_congr ?_ μ.null_false
    intro _; simp
  | cons x xs ih =>
    have h1m : μ.Measurable (F x) := hmeas x (List.mem_cons_self ..)
    have h2m : μ.Measurable (fun c => ∃ a ∈ xs, F a c) :=
      μ.meas_list_exists xs (fun a ha => hmeas a (List.mem_cons_of_mem x ha))
    have h1n : μ.IsNull (F x) := hnull x (List.mem_cons_self ..)
    have h2n : μ.IsNull (fun c => ∃ a ∈ xs, F a c) :=
      ih (fun a ha => hmeas a (List.mem_cons_of_mem x ha))
         (fun a ha => hnull a (List.mem_cons_of_mem x ha))
    have hunion := μ.null_union h1m h2m h1n h2n
    refine μ.null_congr ?_ hunion
    intro c
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨a, ha, hFa⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨a, Or.inr ha, hFa⟩
    · rintro ⟨a, rfl | ha, hFa⟩
      · exact Or.inl hFa
      · exact Or.inr ⟨a, ha, hFa⟩

/-- 全测集在平移下仍为全测集。 -/
theorem full_translate (μ : SublatticeErgodicProb) (v : Coord) {S : Grid → Prop}
    (hm : μ.Measurable S) (hf : μ.IsFull S) :
    μ.IsFull (fun c => S (translate v c)) :=
  μ.null_translate v (μ.meas_compl hm) hf

/-- 三个全测可测事件的交集必然非空（存在同时满足三者的格局 `c`）。 -/
theorem full_inter3_nonempty (μ : SublatticeErgodicProb) {S₁ S₂ S₃ : Grid → Prop}
    (hm1 : μ.Measurable S₁) (hm2 : μ.Measurable S₂) (hm3 : μ.Measurable S₃)
    (hf1 : μ.IsFull S₁) (hf2 : μ.IsFull S₂) (hf3 : μ.IsFull S₃) :
    ∃ c : Grid, S₁ c ∧ S₂ c ∧ S₃ c := by
  exact Classical.byContradiction fun hnone => by
    have h12m := μ.meas_or (μ.meas_compl hm1) (μ.meas_compl hm2)
    have h12n := μ.null_union (μ.meas_compl hm1) (μ.meas_compl hm2) hf1 hf2
    have h123m := μ.meas_or h12m (μ.meas_compl hm3)
    have h123n := μ.null_union h12m (μ.meas_compl hm3) h12n hf3
    apply μ.not_null_true
    apply μ.null_mono μ.meas_true h123m _ h123n
    intro c _
    by_cases h1 : S₁ c
    · by_cases h2 : S₂ c
      · by_cases h3 : S₃ c
        · exact False.elim (hnone ⟨c, h1, h2, h3⟩)
        · exact Or.inr h3
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)

end SublatticeErgodicProb

/-! ### 第二部分：ℤ² 的可数枚举与生命游戏动态事件的 Borel 可测性 -/

/-- 自然数到整数的标准满射编码：`0 ↦ 0, 1 ↦ 1, 2 ↦ -1, 3 ↦ 2, 4 ↦ -2, ...`。 -/
private def natToInt (n : Nat) : Int :=
  if n % 2 = 0 then -((n / 2 : Nat) : Int)
  else (((n + 1) / 2 : Nat) : Int)

private theorem natToInt_surj (z : Int) : ∃ n : Nat, natToInt n = z := by
  by_cases hz : z ≤ 0
  · refine ⟨2 * (-z).toNat, ?_⟩
    unfold natToInt
    have hmod : (2 * (-z).toNat) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    omega
  · refine ⟨2 * z.toNat - 1, ?_⟩
    unfold natToInt
    have hpos : 0 < z.toNat := by omega
    have hmod : (2 * z.toNat - 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte]
    omega

/-- 整数可数交保持可测性。 -/
private theorem meas_forall_int (μ : SublatticeErgodicProb) {F : Int → Grid → Prop}
    (hF : ∀ z : Int, μ.Measurable (F z)) :
    μ.Measurable (fun c => ∀ z : Int, F z c) := by
  have h := μ.meas_iInter (fun n => hF (natToInt n))
  refine μ.meas_congr ?_ h
  intro c
  constructor
  · intro hall z
    rcases natToInt_surj z with ⟨n, rfl⟩
    exact hall n
  · intro hall n
    exact hall (natToInt n)

/-- 二维格点 `Coord = Int × Int` 上的全称量化保持可测性。 -/
theorem SublatticeErgodicProb.meas_forall_coord (μ : SublatticeErgodicProb)
    {F : Coord → Grid → Prop} (hF : ∀ p : Coord, μ.Measurable (F p)) :
    μ.Measurable (fun c => ∀ p : Coord, F p c) := by
  have h := meas_forall_int μ (fun x => meas_forall_int μ (fun y => hF (x, y)))
  refine μ.meas_congr ?_ h
  intro c
  exact ⟨fun hall ⟨x, y⟩ => hall x y, fun hall x y => hall (x, y)⟩

/-- `evolve c t p = b` 对任意时刻 `t`、坐标 `p`、布尔值 `b` 均是 Borel 可测事件。 -/
theorem SublatticeErgodicProb.meas_evolve_cell (μ : SublatticeErgodicProb) (t : Nat) :
    ∀ (p : Coord) (b : Bool), μ.Measurable (fun c => evolve c t p = b) := by
  induction t with
  | zero =>
    intro p b
    exact μ.meas_cell p b
  | succ k ih =>
    intro p b
    have hstep_iff : ∀ c : Grid,
        evolve c (k + 1) p = b ↔
          ∃ (c0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool),
            (lifeRule c0 (boolToNat a1 + boolToNat a2 + boolToNat a3 + boolToNat a4 +
              boolToNat a5 + boolToNat a6 + boolToNat a7 + boolToNat a8) = b) ∧
            evolve c k p = c0 ∧
            evolve c k (coordAdd p (-1, -1)) = a1 ∧
            evolve c k (coordAdd p (-1, 0)) = a2 ∧
            evolve c k (coordAdd p (-1, 1)) = a3 ∧
            evolve c k (coordAdd p (0, -1)) = a4 ∧
            evolve c k (coordAdd p (0, 1)) = a5 ∧
            evolve c k (coordAdd p (1, -1)) = a6 ∧
            evolve c k (coordAdd p (1, 0)) = a7 ∧
            evolve c k (coordAdd p (1, 1)) = a8 := by
      intro c
      constructor
      · intro h
        refine ⟨evolve c k p,
          evolve c k (coordAdd p (-1, -1)), evolve c k (coordAdd p (-1, 0)),
          evolve c k (coordAdd p (-1, 1)), evolve c k (coordAdd p (0, -1)),
          evolve c k (coordAdd p (0, 1)), evolve c k (coordAdd p (1, -1)),
          evolve c k (coordAdd p (1, 0)), evolve c k (coordAdd p (1, 1)),
          h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rintro ⟨c0, a1, a2, a3, a4, a5, a6, a7, a8, hrule, hc0, h1, h2, h3, h4, h5, h6, h7, h8⟩
        change lifeRule (evolve c k p) (liveNeighbors (evolve c k) p) = b
        unfold liveNeighbors
        rw [hc0, h1, h2, h3, h4, h5, h6, h7, h8]
        exact hrule
    refine μ.meas_congr (fun c => (hstep_iff c).symm) ?_
    exact μ.meas_exists_bool fun c0 =>
      μ.meas_exists_bool fun a1 =>
      μ.meas_exists_bool fun a2 =>
      μ.meas_exists_bool fun a3 =>
      μ.meas_exists_bool fun a4 =>
      μ.meas_exists_bool fun a5 =>
      μ.meas_exists_bool fun a6 =>
      μ.meas_exists_bool fun a7 =>
      μ.meas_exists_bool fun a8 =>
        μ.meas_and (μ.meas_const _)
          (μ.meas_and (ih p c0)
          (μ.meas_and (ih (coordAdd p (-1, -1)) a1)
          (μ.meas_and (ih (coordAdd p (-1, 0)) a2)
          (μ.meas_and (ih (coordAdd p (-1, 1)) a3)
          (μ.meas_and (ih (coordAdd p (0, -1)) a4)
          (μ.meas_and (ih (coordAdd p (0, 1)) a5)
          (μ.meas_and (ih (coordAdd p (1, -1)) a6)
          (μ.meas_and (ih (coordAdd p (1, 0)) a7)
                      (ih (coordAdd p (1, 1)) a8)))))))))

/-- 全平面最终消亡事件 `EventuallyDeadEverywhere (evolve c)` 是 Borel 可测的。 -/
theorem SublatticeErgodicProb.meas_eventuallyDeadEverywhere (μ : SublatticeErgodicProb) :
    μ.Measurable (fun c => EventuallyDeadEverywhere (evolve c)) := by
  exact μ.meas_forall_coord fun p =>
    μ.meas_iUnion fun S =>
      μ.meas_iInter fun t =>
        μ.meas_imp_const (t ≥ S) (μ.meas_evolve_cell t p false)

/-- 对任意有限坐标列表 `L` 与点态可测族 `P`，计数上界事件 `countList (fun p => P p c) L ≤ m`
    是 Borel 可测的。 -/
theorem SublatticeErgodicProb.meas_countList_le (μ : SublatticeErgodicProb)
    {P : Coord → Grid → Prop} (hP : ∀ p : Coord, μ.Measurable (P p)) :
    ∀ (L : List Coord) (m : Nat),
      μ.Measurable (fun c => countList (fun p => P p c) L ≤ m) := by
  intro L
  induction L with
  | nil =>
    intro m
    refine μ.meas_congr ?_ μ.meas_true
    intro _; simp [countList]
  | cons q qs ih =>
    intro m
    cases m with
    | zero =>
      have hm := μ.meas_and (μ.meas_compl (hP q)) (ih 0)
      refine μ.meas_congr ?_ hm
      intro c
      simp only [countList]
      by_cases hq : P q c <;> simp [hq]
    | succ m' =>
      have hm := μ.meas_or
        (μ.meas_and (hP q) (ih m'))
        (μ.meas_and (μ.meas_compl (hP q)) (ih (m' + 1)))
      refine μ.meas_congr ?_ hm
      intro c
      simp only [countList]
      by_cases hq : P q c
      · simp [hq]; omega
      · simp [hq]

/-- 对任意点态可测随机坏点集 `P : Coord → Grid → Prop`，
    其具有渐近密度 0 的事件 `HasZeroDensity (fun p => P p c)` 是 Borel 可测的！ -/
theorem SublatticeErgodicProb.meas_hasZeroDensity (μ : SublatticeErgodicProb)
    {P : Coord → Grid → Prop} (hP : ∀ p : Coord, μ.Measurable (P p)) :
    μ.Measurable (fun c => HasZeroDensity (fun p => P p c)) := by
  apply μ.meas_iInter; intro k
  apply μ.meas_imp_const (k ≥ 1)
  apply μ.meas_iUnion; intro N₀
  apply μ.meas_iInter; intro N
  apply μ.meas_imp_const (N ≥ N₀)
  by_cases hk : k = 0
  · subst hk
    refine μ.meas_congr ?_ μ.meas_true
    intro _; simp
  · have hpos : 0 < k := by omega
    have hm := μ.meas_countList_le hP (boxCoords N) (((2 * N + 1) * (2 * N + 1)) / k)
    refine μ.meas_congr ?_ hm
    intro c
    unfold countInBox
    constructor
    · intro hle
      have hdiv := Nat.div_add_mod ((2 * N + 1) * (2 * N + 1)) k
      have h1 : k * countList (fun p => P p c) (boxCoords N) ≤
          k * (((2 * N + 1) * (2 * N + 1)) / k) := Nat.mul_le_mul_left k hle
      omega
    · intro hmul
      exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hmul)

/-! ### 第三部分：随机汤真空 IceNine 的严格 0-1 律 -/

/-- **定理 1（随机汤真空 IceNine 严格 0-1 律）**：
    在任意全支撑、ℤ²-平移不变且遍历的随机汤测度 `μ` 下（包含一切 `0 < p < 1` 的
    i.i.d. `Bernoulli(p)` 随机汤），对**任意有限种子 `seed`**：
    1. `seed` 以**正概率**将随机汤处处清零，当且仅当**未加种子的纯随机汤本身以概率 1 处处清零**；
    2. `seed` 以**条件概率 1** 将随机汤处处清零，同样当且仅当纯随机汤本身以概率 1 处处清零。

    换言之：在遍历随机汤中，有限种子既不可能将消亡概率从 `0` 提升为任意正数，
    也不可能将消亡概率从 `0` 提升为 `1`。 -/
theorem randomSoup_vacuum_zero_one_law (μ : SublatticeErgodicProb) (seed : FiniteSeed) :
    (¬ μ.IsNull (fun c => MatchesSeed seed c ∧ EventuallyDeadEverywhere (evolve c)) ↔
      μ.IsFull (fun c => EventuallyDeadEverywhere (evolve c))) ∧
    (μ.IsNull (fun c => MatchesSeed seed c ∧ ¬ EventuallyDeadEverywhere (evolve c)) ↔
      μ.IsFull (fun c => EventuallyDeadEverywhere (evolve c))) := by
  have hm_vac : μ.Measurable (fun c => EventuallyDeadEverywhere (evolve c)) :=
    μ.meas_eventuallyDeadEverywhere
  have hm_seed : μ.Measurable (MatchesSeed seed) := μ.meas_matchesSeed seed
  have hinv : ∀ (v : Coord) (c : Grid),
      EventuallyDeadEverywhere (evolve (translate v c)) ↔ EventuallyDeadEverywhere (evolve c) := by
    intro v c
    constructor
    · intro h p
      rcases h (coordSub p v) with ⟨S, hS⟩
      refine ⟨S, fun t ht => ?_⟩
      have h1 := hS t ht
      rw [evolve_translate] at h1
      have heq : coordAdd (coordSub p v) v = p := coordAdd_sub_cancel p v
      rwa [heq] at h1
    · intro h p
      rcases h (coordAdd p v) with ⟨S, hS⟩
      refine ⟨S, fun t ht => ?_⟩
      rw [evolve_translate]
      exact hS t ht
  have h01 : μ.IsNull (fun c => EventuallyDeadEverywhere (evolve c)) ∨
      μ.IsFull (fun c => EventuallyDeadEverywhere (evolve c)) :=
    μ.sublattice_ergodic 1 1 (by omega) (by omega) hm_vac (hinv (1, 0)) (hinv (0, 1))
  have hpart1 : ¬ μ.IsNull (fun c => MatchesSeed seed c ∧ EventuallyDeadEverywhere (evolve c)) ↔
      μ.IsFull (fun c => EventuallyDeadEverywhere (evolve c)) := by
    constructor
    · intro hpos
      rcases h01 with hnull | hfull
      · exfalso
        apply hpos
        exact μ.null_mono (μ.meas_and hm_seed hm_vac) hm_vac (fun _ h => h.2) hnull
      · exact hfull
    · intro hfull hnull_inter
      apply μ.not_null_seed seed
      have hunion := μ.null_union (μ.meas_and hm_seed hm_vac) (μ.meas_compl hm_vac) hnull_inter hfull
      apply μ.null_mono hm_seed (μ.meas_or (μ.meas_and hm_seed hm_vac) (μ.meas_compl hm_vac)) _ hunion
      intro c hc
      by_cases hv : EventuallyDeadEverywhere (evolve c)
      · exact Or.inl ⟨hc, hv⟩
      · exact Or.inr hv
  refine ⟨hpart1, ?_⟩
  constructor
  · intro hcond1
    apply hpart1.mp
    intro hnull_pos
    apply μ.not_null_seed seed
    have hunion := μ.null_union (μ.meas_and hm_seed hm_vac) (μ.meas_and hm_seed (μ.meas_compl hm_vac))
      hnull_pos hcond1
    apply μ.null_mono hm_seed
      (μ.meas_or (μ.meas_and hm_seed hm_vac) (μ.meas_and hm_seed (μ.meas_compl hm_vac))) _ hunion
    intro c hc
    by_cases hv : EventuallyDeadEverywhere (evolve c)
    · exact Or.inl ⟨hc, hv⟩
    · exact Or.inr ⟨hc, hv⟩
  · intro hfull
    exact μ.null_mono (μ.meas_and hm_seed (μ.meas_compl hm_vac)) (μ.meas_compl hm_vac)
      (fun _ h => h.2) hfull

/-! ### 第四部分：随机汤周期晶体/琼脂 IceNine 零概率不存在定理 -/

/-- 目标轨迹 `A` 具有空间周期 `(Px, 0)` 与 `(0, Py)` 以及时间周期 `Pt`（均为正整数）。 -/
def IsSpaceTimePeriodic (Px Py Pt : Nat) (A : Trajectory) : Prop :=
  Px > 0 ∧ Py > 0 ∧ Pt > 0 ∧
  (∀ t : Nat, ∀ p : Coord, A t (coordAdd p ((Px : Int), 0)) = A t p) ∧
  (∀ t : Nat, ∀ p : Coord, A t (coordAdd p (0, (Py : Int))) = A t p) ∧
  (∀ t : Nat, ∀ p : Coord, A (t + Pt) p = A t p)

/-- 随机汤上的零密度缺陷 IceNine 收敛事件：
    格局 `c` 经过演化后，在某个渐近密度为 0 的缺陷集 `E` 之外，逐点收敛到目标轨迹 `A` 的
    某个 D₄ 旋转、平移、双向时间相位拷贝。 -/
def ConvergesToCopyWithZeroDensityDefects (A : Trajectory) (c : Grid) : Prop :=
  ∃ (φ₁ φ₂ : Nat) (g : D4) (v : Coord) (E : Coord → Prop),
    HasZeroDensity E ∧
    ∀ x : Coord, ¬ E x →
      ∃ T : Nat, ∀ t : Nat, t ≥ T →
        evolve c (t + φ₁) x = A (t + φ₂) (coordAdd (g.apply x) v)

/-- 固定参数 `θ = (r, g, vx, vy)` 对应的规范目标轨迹。 -/
private def shiftedTraj (A : Trajectory) (r : Nat) (g : D4) (vx vy : Nat) : Trajectory :=
  fun t x => A (t + r) (coordAdd (g.apply x) ((vx : Int), (vy : Int)))

/-- 相对于目标轨迹 `B` 未能最终逐点收敛的坏格点集合。 -/
private def BadCells (B : Trajectory) (c : Grid) : Coord → Prop :=
  fun x => ¬ (∃ T : Nat, ∀ t : Nat, t ≥ T → evolve c t x = B t x)

/-- 格局 `c` 在零密度坏点外收敛于固定轨迹 `B`。 -/
private def ConvergesToFixed (B : Trajectory) (c : Grid) : Prop :=
  HasZeroDensity (BadCells B c)

private theorem convergesToFixed_iff_exists_zeroDensity (B : Trajectory) (c : Grid) :
    ConvergesToFixed B c ↔
      ∃ E : Coord → Prop, HasZeroDensity E ∧
        ∀ x : Coord, ¬ E x → ∃ T : Nat, ∀ t : Nat, t ≥ T → evolve c t x = B t x := by
  constructor
  · intro h
    refine ⟨BadCells B c, h, fun x hx => ?_⟩
    exact Classical.byContradiction hx
  · rintro ⟨E, hE, hconv⟩
    apply hasZeroDensity_mono _ hE
    intro x hbad
    exact Classical.byContradiction fun hne => hbad (hconv x hne)

/-- 固定轨迹 `B` 对应的零密度收敛事件 `ConvergesToFixed B` 是 Borel 可测的！ -/
private theorem meas_convergesToFixed (μ : SublatticeErgodicProb) (B : Trajectory) :
    μ.Measurable (ConvergesToFixed B) := by
  apply μ.meas_hasZeroDensity (P := fun x c => BadCells B c x)
  intro x
  apply μ.meas_compl
  apply μ.meas_iUnion; intro T
  apply μ.meas_iInter; intro t
  apply μ.meas_imp_const (t ≥ T)
  exact μ.meas_evolve_cell t x (B t x)

/-- 枚举全部 8 个 D₄ 对称元素。 -/
private def allD4 : List D4 :=
  [.id, .rot90, .rot180, .rot270, .flipX, .flipY, .flipDiag, .flipAntiDiag]

private theorem mem_allD4 (g : D4) : g ∈ allD4 := by
  cases g <;> simp [allD4]

/-- 枚举空间-时间周期晶体 `A` 的全部有限轨道参数 `(r, g, vx, vy)`。 -/
private def orbitParams (Px Py Pt : Nat) : List (Nat × D4 × Nat × Nat) :=
  (List.range Pt).flatMap fun r =>
    allD4.flatMap fun g =>
      (List.range Px).flatMap fun vx =>
        (List.range Py).map fun vy => (r, g, vx, vy)

private theorem mem_orbitParams {Px Py Pt r vx vy : Nat} {g : D4}
    (hr : r < Pt) (hvx : vx < Px) (hvy : vy < Py) :
    (r, g, vx, vy) ∈ orbitParams Px Py Pt := by
  simp only [orbitParams, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨r, hr, g, mem_allD4 g, vx, hvx, vy, hvy, rfl⟩

/-- 空间周期 `(Px, 0)` 的整数倍平移不变性。 -/
private theorem periodic_shift_x {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A) (t : Nat) (k : Int) (p : Coord) :
    A t (coordAdd p (k * (Px : Int), 0)) = A t p := by
  rcases hper with ⟨_, _, _, hpx, _, _⟩
  have hnat : ∀ (n : Nat) (z : Coord), A t (coordAdd z ((n : Int) * (Px : Int), 0)) = A t z := by
    intro n
    induction n with
    | zero => intro z; simp [coordAdd_zero]
    | succ m ih =>
      intro z
      have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
      have heq : coordAdd z (((m + 1 : Nat) : Int) * (Px : Int), 0) =
          coordAdd (coordAdd z ((m : Int) * (Px : Int), 0)) ((Px : Int), 0) := by
        rcases z with ⟨zx, zy⟩
        apply Prod.ext
        · dsimp only [coordAdd]; rw [hcast, Int.add_mul, Int.one_mul]; omega
        · dsimp only [coordAdd]; omega
      rw [heq, hpx, ih]
  by_cases hk : 0 ≤ k
  · have h := hnat k.toNat p
    have hk_eq : (k.toNat : Int) = k := by omega
    rw [hk_eq] at h; exact h
  · have h := hnat (-k).toNat (coordAdd p (k * (Px : Int), 0))
    have hk_eq : ((-k).toNat : Int) = -k := by omega
    rw [hk_eq] at h
    have heq : coordAdd (coordAdd p (k * (Px : Int), 0)) (-k * (Px : Int), 0) = p := by
      rcases p with ⟨px, py⟩
      apply Prod.ext
      · dsimp only [coordAdd]; rw [Int.neg_mul]; omega
      · dsimp only [coordAdd]; omega
    rw [heq] at h; exact h.symm

/-- 空间周期 `(0, Py)` 的整数倍平移不变性。 -/
private theorem periodic_shift_y {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A) (t : Nat) (k : Int) (p : Coord) :
    A t (coordAdd p (0, k * (Py : Int))) = A t p := by
  rcases hper with ⟨_, _, _, _, hpy, _⟩
  have hnat : ∀ (n : Nat) (z : Coord), A t (coordAdd z (0, (n : Int) * (Py : Int))) = A t z := by
    intro n
    induction n with
    | zero => intro z; simp [coordAdd_zero]
    | succ m ih =>
      intro z
      have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
      have heq : coordAdd z (0, ((m + 1 : Nat) : Int) * (Py : Int)) =
          coordAdd (coordAdd z (0, (m : Int) * (Py : Int))) (0, (Py : Int)) := by
        rcases z with ⟨zx, zy⟩
        apply Prod.ext
        · dsimp only [coordAdd]; omega
        · dsimp only [coordAdd]; rw [hcast, Int.add_mul, Int.one_mul]; omega
      rw [heq, hpy, ih]
  by_cases hk : 0 ≤ k
  · have h := hnat k.toNat p
    have hk_eq : (k.toNat : Int) = k := by omega
    rw [hk_eq] at h; exact h
  · have h := hnat (-k).toNat (coordAdd p (0, k * (Py : Int)))
    have hk_eq : ((-k).toNat : Int) = -k := by omega
    rw [hk_eq] at h
    have heq : coordAdd (coordAdd p (0, k * (Py : Int))) (0, -k * (Py : Int)) = p := by
      rcases p with ⟨px, py⟩
      apply Prod.ext
      · dsimp only [coordAdd]; omega
      · dsimp only [coordAdd]; rw [Int.neg_mul]; omega
    rw [heq] at h; exact h.symm

/-- 时间周期 `Pt` 的自然数倍平移不变性与同余等值性。 -/
private theorem periodic_shift_t {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A) (t k : Nat) (p : Coord) :
    A (t + k * Pt) p = A t p := by
  rcases hper with ⟨_, _, _, _, _, hpt⟩
  induction k with
  | zero => simp
  | succ m ih =>
    have heq : t + (m + 1) * Pt = (t + m * Pt) + Pt := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    rw [heq, hpt, ih]

private theorem periodic_t_of_mod_eq {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A) {t₁ t₂ : Nat} (hmod : t₁ % Pt = t₂ % Pt) (p : Coord) :
    A t₁ p = A t₂ p := by
  have h1 : t₁ = t₁ % Pt + (t₁ / Pt) * Pt := by
    have := Nat.div_add_mod t₁ Pt; rw [Nat.mul_comm] at this; omega
  have h2 : t₂ = t₂ % Pt + (t₂ / Pt) * Pt := by
    have := Nat.div_add_mod t₂ Pt; rw [Nat.mul_comm] at this; omega
  conv => lhs; rw [h1]
  conv => rhs; rw [h2]
  rw [periodic_shift_t hper, periodic_shift_t hper, hmod]

/-- 周期轨迹的任意双向时间偏移、D₄ 对称与整数平移拷贝均可化归为有限列表 `orbitParams` 中的规范成员。 -/
private theorem convergesToCopy_iff_finOrbit {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A) (c : Grid) :
    ConvergesToCopyWithZeroDensityDefects A c ↔
      ∃ θ ∈ orbitParams Px Py Pt,
        ConvergesToFixed (shiftedTraj A θ.1 θ.2.1 θ.2.2.1 θ.2.2.2) c := by
  rcases hper with ⟨hPx, hPy, hPt, hpx, hpy, hpt⟩
  have hper' : IsSpaceTimePeriodic Px Py Pt A := ⟨hPx, hPy, hPt, hpx, hpy, hpt⟩
  constructor
  · rintro ⟨φ₁, φ₂, g, v, E, hE, hconv⟩
    rcases v with ⟨vx, vy⟩
    let r : Nat := (φ₂ + Pt - (φ₁ % Pt)) % Pt
    let rx : Nat := (vx % (Px : Int)).toNat
    let ry : Nat := (vy % (Py : Int)).toNat
    have hr : r < Pt := Nat.mod_lt _ hPt
    have hrx_nonneg : 0 ≤ vx % (Px : Int) := Int.emod_nonneg vx (by omega)
    have hrx_lt : vx % (Px : Int) < (Px : Int) := Int.emod_lt_of_pos vx (by omega)
    have hry_nonneg : 0 ≤ vy % (Py : Int) := Int.emod_nonneg vy (by omega)
    have hry_lt : vy % (Py : Int) < (Py : Int) := Int.emod_lt_of_pos vy (by omega)
    have hrx : rx < Px := by dsimp only [rx]; omega
    have hry : ry < Py := by dsimp only [ry]; omega
    refine ⟨(r, g, rx, ry), mem_orbitParams hr hrx hry, ?_⟩
    rw [convergesToFixed_iff_exists_zeroDensity]
    refine ⟨E, hE, ?_⟩
    intro x hx
    rcases hconv x hx with ⟨T, hT⟩
    refine ⟨T + φ₁, ?_⟩
    intro t ht
    have hstep := hT (t - φ₁) (by omega)
    have hsub : (t - φ₁) + φ₁ = t := by omega
    rw [hsub] at hstep
    rw [hstep]
    dsimp only [shiftedTraj]
    have hmod_t : ((t - φ₁) + φ₂) % Pt = (t + r) % Pt := by
      have hφ1_lt : φ₁ % Pt < Pt := Nat.mod_lt φ₁ hPt
      have hdiv : Pt * (φ₁ / Pt) + φ₁ % Pt = φ₁ := Nat.div_add_mod φ₁ Pt
      have heq_sum : ((t - φ₁) + φ₂) + (φ₁ / Pt + 1) * Pt = t + (φ₂ + Pt - (φ₁ % Pt)) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (φ₁ / Pt) Pt]
        omega
      have h1 : ((t - φ₁) + φ₂) % Pt = (t + (φ₂ + Pt - (φ₁ % Pt))) % Pt := by
        rw [← heq_sum, Nat.add_mul_mod_self_right]
      have h2 : (t + r) % Pt = (t + (φ₂ + Pt - (φ₁ % Pt))) % Pt := by
        dsimp only [r]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      omega
    rw [periodic_t_of_mod_eq hper' hmod_t]
    have hrx_eq : (rx : Int) = vx % (Px : Int) := by dsimp only [rx]; omega
    have hry_eq : (ry : Int) = vy % (Py : Int) := by dsimp only [ry]; omega
    have hdivx : (Px : Int) * (vx / (Px : Int)) + (rx : Int) = vx := by
      rw [hrx_eq]; exact Int.mul_ediv_add_emod vx (Px : Int)
    have hdivy : (Py : Int) * (vy / (Py : Int)) + (ry : Int) = vy := by
      rw [hry_eq]; exact Int.mul_ediv_add_emod vy (Py : Int)
    have hcoord : coordAdd (g.apply x) (vx, vy) =
        coordAdd (coordAdd (coordAdd (g.apply x) ((rx : Int), (ry : Int)))
          ((vx / (Px : Int)) * (Px : Int), 0)) (0, (vy / (Py : Int)) * (Py : Int)) := by
      rcases g.apply x with ⟨gx, gy⟩
      apply Prod.ext
      · dsimp only [coordAdd]; rw [Int.mul_comm]; omega
      · dsimp only [coordAdd]; rw [Int.mul_comm]; omega
    rw [hcoord, periodic_shift_y hper', periodic_shift_x hper']
  · rintro ⟨⟨r, g, vx, vy⟩, _, hfix⟩
    rw [convergesToFixed_iff_exists_zeroDensity] at hfix
    rcases hfix with ⟨E, hE, hconv⟩
    refine ⟨0, r, g, ((vx : Int), (vy : Int)), E, hE, ?_⟩
    intro x hx
    rcases hconv x hx with ⟨T, hT⟩
    exact ⟨T, fun t ht => by simpa [shiftedTraj] using hT t ht⟩

/-- 规范轨道成员 `shiftedTraj A r g vx vy` 关于公共正方形周期 `P = Px * Py` 具有双向空间周期性。 -/
private theorem shiftedTraj_periodic_P {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A) (r : Nat) (g : D4) (vx vy : Nat) :
    let P := Px * Py
    (∀ t x, shiftedTraj A r g vx vy t (coordAdd x ((P : Int), 0)) = shiftedTraj A r g vx vy t x) ∧
    (∀ t x, shiftedTraj A r g vx vy t (coordAdd x (0, (P : Int))) = shiftedTraj A r g vx vy t x) := by
  intro P
  have hshift_axis : ∀ (t : Nat) (z : Coord) (w : Coord),
      (w = ((P : Int), 0) ∨ w = (-(P : Int), 0) ∨ w = (0, (P : Int)) ∨ w = (0, -(P : Int))) →
      A t (coordAdd z w) = A t z := by
    intro t z w hw
    have hP_cast : (P : Int) = (Px : Int) * (Py : Int) := by
      dsimp only [P]; exact Int.natCast_mul Px Py
    rcases hw with rfl | rfl | rfl | rfl
    · have heq : ((P : Int), (0 : Int)) = ((Py : Int) * (Px : Int), 0) := by
        apply Prod.ext; · rw [hP_cast, Int.mul_comm]
        · rfl
      rw [heq]; exact periodic_shift_x hper t (Py : Int) z
    · have heq : (-(P : Int), (0 : Int)) = ((-(Py : Int)) * (Px : Int), 0) := by
        apply Prod.ext; · rw [hP_cast, Int.neg_mul, Int.mul_comm]
        · rfl
      rw [heq]; exact periodic_shift_x hper t (-(Py : Int)) z
    · have heq : ((0 : Int), (P : Int)) = (0, (Px : Int) * (Py : Int)) := by
        apply Prod.ext; · rfl
        · rw [hP_cast]
      rw [heq]; exact periodic_shift_y hper t (Px : Int) z
    · have heq : ((0 : Int), -(P : Int)) = (0, (-(Px : Int)) * (Py : Int)) := by
        apply Prod.ext; · rfl
        · rw [hP_cast, Int.neg_mul]
      rw [heq]; exact periodic_shift_y hper t (-(Px : Int)) z
  constructor
  · intro t x
    dsimp only [shiftedTraj]
    rw [D4.apply_add, coordAdd_right_comm]
    exact hshift_axis (t + r) _ (g.apply ((P : Int), 0)) (D4.apply_axis_x g (P : Int))
  · intro t x
    dsimp only [shiftedTraj]
    rw [D4.apply_add, coordAdd_right_comm]
    exact hshift_axis (t + r) _ (g.apply (0, (P : Int))) (D4.apply_axis_y g (P : Int))

/-- 若轨迹 `B` 具有空间周期 `w`，则事件 `ConvergesToFixed B` 在 `translate w` 下严格不变。 -/
private theorem convergesToFixed_translate_iff {B : Trajectory} {w : Coord}
    (hBw : ∀ t x, B t (coordAdd x w) = B t x) (c : Grid) :
    ConvergesToFixed B (translate w c) ↔ ConvergesToFixed B c := by
  rw [convergesToFixed_iff_exists_zeroDensity, convergesToFixed_iff_exists_zeroDensity]
  constructor
  · rintro ⟨E, hE, hconv⟩
    refine ⟨fun x => E (coordAdd x (coordNeg w)), hasZeroDensity_translate (coordNeg w) hE, ?_⟩
    intro x hx
    rcases hconv (coordAdd x (coordNeg w)) hx with ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    have h := hT t ht
    rw [evolve_translate] at h
    have hxw : coordAdd (coordAdd x (coordNeg w)) w = x := by
      rcases x with ⟨xx, xy⟩; rcases w with ⟨wx, wy⟩
      apply Prod.ext <;> dsimp only [coordAdd, coordNeg] <;> omega
    rw [hxw] at h
    have hBx : B t (coordAdd x (coordNeg w)) = B t x := by
      have := hBw t (coordAdd x (coordNeg w))
      rw [hxw] at this
      exact this.symm
    rw [h, hBx]
  · rintro ⟨E, hE, hconv⟩
    refine ⟨fun x => E (coordAdd x w), hasZeroDensity_translate w hE, ?_⟩
    intro x hx
    rcases hconv (coordAdd x w) hx with ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    rw [evolve_translate, hT t ht, hBw t x]

/-- 周期轨迹 `B` 若与自身单位平移共享同一个演化格局 `c`（在零密度缺陷外），
    则 `B` 必然恒等于 `false`！ -/
private theorem periodic_traj_dead_of_unit_shift_witness
    {P Pt : Nat} {B : Trajectory}
    (hP : P > 0) (hPt : Pt > 0)
    (hBx : ∀ t x, B t (coordAdd x ((P : Int), 0)) = B t x)
    (hBy : ∀ t x, B t (coordAdd x (0, (P : Int))) = B t x)
    (hBt : ∀ t x, B (t + Pt) x = B t x)
    {c : Grid}
    (h0 : ConvergesToFixed B c)
    (h1 : ConvergesToFixed B (translate (1, 0) c))
    (h2 : ConvergesToFixed B (translate (0, 1) c)) :
    ∀ (t : Nat) (x : Coord), B t x = false := by
  rw [convergesToFixed_iff_exists_zeroDensity] at h0 h1 h2
  rcases h0 with ⟨E₀, hE₀, hconv0⟩
  rcases h1 with ⟨E₁, hE₁, hconv1⟩
  rcases h2 with ⟨E₂, hE₂, hconv2⟩
  let E_all : Coord → Prop := fun x => E₀ x ∨ E₁ x ∨ E₂ x
  have hE_all : HasZeroDensity E_all :=
    hasZeroDensity_union hE₀ (hasZeroDensity_union hE₁ hE₂)
  rcases zeroDensity_has_clean_box hE_all (P + 2) with ⟨z₀, hclean⟩
  have hBt_mul : ∀ (t k : Nat) (x : Coord), B (t + k * Pt) x = B t x := by
    intro t k x
    induction k with
    | zero => simp
    | succ m ih =>
      have heq : t + (m + 1) * Pt = (t + m * Pt) + Pt := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      rw [heq, hBt, ih]
  have hstep_x : ∀ δ : Coord, InBox (P + 1) δ →
      ∀ t : Nat, B t (coordAdd (coordAdd z₀ δ) (1, 0)) = B t (coordAdd z₀ δ) := by
    intro δ hδ t
    have h1_in : InBox (P + 2) δ := by
      rcases hδ with ⟨a, b, c1, d⟩; refine ⟨by omega, by omega, by omega, by omega⟩
    have h2_in : InBox (P + 2) (coordAdd δ (1, 0)) := by
      rcases hδ with ⟨a, b, c1, d⟩; simp only [InBox, coordAdd]
      refine ⟨by omega, by omega, by omega, by omega⟩
    have hnotE1 : ¬ E₁ (coordAdd z₀ δ) := fun h => hclean δ h1_in (Or.inr (Or.inl h))
    have hnotE0 : ¬ E₀ (coordAdd (coordAdd z₀ δ) (1, 0)) := by
      intro h
      have heq : coordAdd (coordAdd z₀ δ) (1, 0) = coordAdd z₀ (coordAdd δ (1, 0)) := by
        rcases z₀ with ⟨zx, zy⟩; rcases δ with ⟨dx, dy⟩
        apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [heq] at h
      exact hclean (coordAdd δ (1, 0)) h2_in (Or.inl h)
    rcases hconv1 (coordAdd z₀ δ) hnotE1 with ⟨T₁, hT₁⟩
    rcases hconv0 (coordAdd (coordAdd z₀ δ) (1, 0)) hnotE0 with ⟨T₂, hT₂⟩
    let k : Nat := T₁ + T₂
    have hge1 : t + k * Pt ≥ T₁ := by
      have : k ≤ k * Pt := Nat.le_mul_of_pos_right k hPt
      omega
    have hge2 : t + k * Pt ≥ T₂ := by
      have : k ≤ k * Pt := Nat.le_mul_of_pos_right k hPt
      omega
    have heq1 := hT₁ (t + k * Pt) hge1
    rw [evolve_translate] at heq1
    have heq2 := hT₂ (t + k * Pt) hge2
    rw [← hBt_mul t k (coordAdd (coordAdd z₀ δ) (1, 0)), ← hBt_mul t k (coordAdd z₀ δ)]
    rw [← heq2, heq1]
  have hstep_y : ∀ δ : Coord, InBox (P + 1) δ →
      ∀ t : Nat, B t (coordAdd (coordAdd z₀ δ) (0, 1)) = B t (coordAdd z₀ δ) := by
    intro δ hδ t
    have h1_in : InBox (P + 2) δ := by
      rcases hδ with ⟨a, b, c1, d⟩; refine ⟨by omega, by omega, by omega, by omega⟩
    have h2_in : InBox (P + 2) (coordAdd δ (0, 1)) := by
      rcases hδ with ⟨a, b, c1, d⟩; simp only [InBox, coordAdd]
      refine ⟨by omega, by omega, by omega, by omega⟩
    have hnotE2 : ¬ E₂ (coordAdd z₀ δ) := fun h => hclean δ h1_in (Or.inr (Or.inr h))
    have hnotE0 : ¬ E₀ (coordAdd (coordAdd z₀ δ) (0, 1)) := by
      intro h
      have heq : coordAdd (coordAdd z₀ δ) (0, 1) = coordAdd z₀ (coordAdd δ (0, 1)) := by
        rcases z₀ with ⟨zx, zy⟩; rcases δ with ⟨dx, dy⟩
        apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [heq] at h
      exact hclean (coordAdd δ (0, 1)) h2_in (Or.inl h)
    rcases hconv2 (coordAdd z₀ δ) hnotE2 with ⟨T₁, hT₁⟩
    rcases hconv0 (coordAdd (coordAdd z₀ δ) (0, 1)) hnotE0 with ⟨T₂, hT₂⟩
    let k : Nat := T₁ + T₂
    have hge1 : t + k * Pt ≥ T₁ := by
      have : k ≤ k * Pt := Nat.le_mul_of_pos_right k hPt
      omega
    have hge2 : t + k * Pt ≥ T₂ := by
      have : k ≤ k * Pt := Nat.le_mul_of_pos_right k hPt
      omega
    have heq1 := hT₁ (t + k * Pt) hge1
    rw [evolve_translate] at heq1
    have heq2 := hT₂ (t + k * Pt) hge2
    rw [← hBt_mul t k (coordAdd (coordAdd z₀ δ) (0, 1)), ← hBt_mul t k (coordAdd z₀ δ)]
    rw [← heq2, heq1]
  -- 1. 推出 B 在整个基础网格 `z₀ + [0, P] × [0, P]` 上与 `z₀` 等值
  have hwalk_x : ∀ (n : Nat), n ≤ P → ∀ t : Nat, B t (coordAdd z₀ ((n : Int), 0)) = B t z₀ := by
    intro n
    induction n with
    | zero => intro _ t; simp [coordAdd_zero]
    | succ m ih =>
      intro hm t
      have heq : coordAdd z₀ (((m + 1 : Nat) : Int), 0) =
          coordAdd (coordAdd z₀ ((m : Int), 0)) (1, 0) := by
        rcases z₀ with ⟨zx, zy⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [heq, hstep_x ((m : Int), 0) ⟨by omega, by omega, by omega, by omega⟩ t, ih (by omega) t]
  have hwalk_xy : ∀ (nx ny : Nat), nx ≤ P → ny ≤ P →
      ∀ t : Nat, B t (coordAdd z₀ ((nx : Int), (ny : Int))) = B t z₀ := by
    intro nx ny hnx
    induction ny with
    | zero => intro _ t; exact hwalk_x nx hnx t
    | succ m ih =>
      intro hm t
      have heq : coordAdd z₀ ((nx : Int), ((m + 1 : Nat) : Int)) =
          coordAdd (coordAdd z₀ ((nx : Int), (m : Int))) (0, 1) := by
        rcases z₀ with ⟨zx, zy⟩; apply Prod.ext <;> dsimp only [coordAdd] <;> omega
      rw [heq, hstep_y ((nx : Int), (m : Int)) ⟨by omega, by omega, by omega, by omega⟩ t,
        ih (by omega) t]
  -- 2. 由空间周期 `(P, 0)` 与 `(0, P)` 推出 `B` 在全平面 `ℤ²` 上空间恒常！
  have hB_const : ∀ (t : Nat) (x : Coord), B t x = B t z₀ := by
    have hshiftX : ∀ (t : Nat) (k : Int) (z : Coord), B t (coordAdd z (k * (P : Int), 0)) = B t z := by
      intro t k
      have hnat : ∀ (n : Nat) (z : Coord), B t (coordAdd z ((n : Int) * (P : Int), 0)) = B t z := by
        intro n
        induction n with
        | zero => intro z; simp [coordAdd_zero]
        | succ m ih =>
          intro z
          have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
          have heq : coordAdd z (((m + 1 : Nat) : Int) * (P : Int), 0) =
              coordAdd (coordAdd z ((m : Int) * (P : Int), 0)) ((P : Int), 0) := by
            rcases z with ⟨zx, zy⟩
            apply Prod.ext
            · dsimp only [coordAdd]; rw [hcast, Int.add_mul, Int.one_mul]; omega
            · dsimp only [coordAdd]; omega
          rw [heq, hBx, ih]
      intro z
      by_cases hk : 0 ≤ k
      · have h := hnat k.toNat z; have hk_eq : (k.toNat : Int) = k := by omega
        rw [hk_eq] at h; exact h
      · have h := hnat (-k).toNat (coordAdd z (k * (P : Int), 0))
        have hk_eq : ((-k).toNat : Int) = -k := by omega
        rw [hk_eq] at h
        have heq : coordAdd (coordAdd z (k * (P : Int), 0)) (-k * (P : Int), 0) = z := by
          rcases z with ⟨zx, zy⟩
          apply Prod.ext
          · dsimp only [coordAdd]; rw [Int.neg_mul]; omega
          · dsimp only [coordAdd]; omega
        rw [heq] at h; exact h.symm
    have hshiftY : ∀ (t : Nat) (k : Int) (z : Coord), B t (coordAdd z (0, k * (P : Int))) = B t z := by
      intro t k
      have hnat : ∀ (n : Nat) (z : Coord), B t (coordAdd z (0, (n : Int) * (P : Int))) = B t z := by
        intro n
        induction n with
        | zero => intro z; simp [coordAdd_zero]
        | succ m ih =>
          intro z
          have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
          have heq : coordAdd z (0, ((m + 1 : Nat) : Int) * (P : Int)) =
              coordAdd (coordAdd z (0, (m : Int) * (P : Int))) (0, (P : Int)) := by
            rcases z with ⟨zx, zy⟩
            apply Prod.ext
            · dsimp only [coordAdd]; omega
            · dsimp only [coordAdd]; rw [hcast, Int.add_mul, Int.one_mul]; omega
          rw [heq, hBy, ih]
      intro z
      by_cases hk : 0 ≤ k
      · have h := hnat k.toNat z; have hk_eq : (k.toNat : Int) = k := by omega
        rw [hk_eq] at h; exact h
      · have h := hnat (-k).toNat (coordAdd z (0, k * (P : Int)))
        have hk_eq : ((-k).toNat : Int) = -k := by omega
        rw [hk_eq] at h
        have heq : coordAdd (coordAdd z (0, k * (P : Int))) (0, -k * (P : Int)) = z := by
          rcases z with ⟨zx, zy⟩
          apply Prod.ext
          · dsimp only [coordAdd]; omega
          · dsimp only [coordAdd]; rw [Int.neg_mul]; omega
        rw [heq] at h; exact h.symm
    intro t x
    let dx : Int := x.1 - z₀.1
    let dy : Int := x.2 - z₀.2
    let rx : Int := dx % (P : Int)
    let ry : Int := dy % (P : Int)
    have hrx0 : 0 ≤ rx := Int.emod_nonneg dx (by omega)
    have hrxP : rx < (P : Int) := Int.emod_lt_of_pos dx (by omega)
    have hry0 : 0 ≤ ry := Int.emod_nonneg dy (by omega)
    have hryP : ry < (P : Int) := Int.emod_lt_of_pos dy (by omega)
    have hdivx : (P : Int) * (dx / (P : Int)) + rx = dx := Int.mul_ediv_add_emod dx (P : Int)
    have hdivy : (P : Int) * (dy / (P : Int)) + ry = dy := Int.mul_ediv_add_emod dy (P : Int)
    have hx_eq : x = coordAdd (coordAdd (coordAdd z₀ ((rx.toNat : Int), (ry.toNat : Int)))
        ((dx / (P : Int)) * (P : Int), 0)) (0, (dy / (P : Int)) * (P : Int)) := by
      rcases x with ⟨xx, xy⟩; rcases z₀ with ⟨zx, zy⟩
      apply Prod.ext
      · dsimp only [coordAdd, dx] at *; rw [Int.mul_comm]; omega
      · dsimp only [coordAdd, dy] at *; rw [Int.mul_comm]; omega
    rw [hx_eq, hshiftY, hshiftX]
    exact hwalk_xy rx.toNat ry.toNat (by omega) (by omega) t
  -- 3. 利用 `z₀` 处的洁净 `3×3` 邻域与 `step_uniform_neighborhood` 推出 `B` 恒为 `false`
  have hbox_conv : ∀ δ : Coord, InBox 1 δ →
      ∃ T : Nat, ∀ t : Nat, t ≥ T → evolve c t (coordAdd z₀ δ) = B t z₀ := by
    intro δ hδ
    have hnotE0 : ¬ E₀ (coordAdd z₀ δ) := by
      intro h
      apply hclean δ
      · rcases hδ with ⟨a, b, c1, d⟩; refine ⟨by omega, by omega, by omega, by omega⟩
      · exact Or.inl h
    rcases hconv0 (coordAdd z₀ δ) hnotE0 with ⟨T, hT⟩
    exact ⟨T, fun t ht => by rw [hT t ht, hB_const]⟩
  rcases hbox_conv (-1, -1) ⟨by omega, by omega, by omega, by omega⟩ with ⟨T1, hT1⟩
  rcases hbox_conv (-1,  0) ⟨by omega, by omega, by omega, by omega⟩ with ⟨T2, hT2⟩
  rcases hbox_conv (-1,  1) ⟨by omega, by omega, by omega, by omega⟩ with ⟨T3, hT3⟩
  rcases hbox_conv ( 0, -1) ⟨by omega, by omega, by omega, by omega⟩ with ⟨T4, hT4⟩
  rcases hbox_conv ( 0,  0) ⟨by omega, by omega, by omega, by omega⟩ with ⟨T5, hT5⟩
  rcases hbox_conv ( 0,  1) ⟨by omega, by omega, by omega, by omega⟩ with ⟨T6, hT6⟩
  rcases hbox_conv ( 1, -1) ⟨by omega, by omega, by omega, by omega⟩ with ⟨T7, hT7⟩
  rcases hbox_conv ( 1,  0) ⟨by omega, by omega, by omega, by omega⟩ with ⟨T8, hT8⟩
  rcases hbox_conv ( 1,  1) ⟨by omega, by omega, by omega, by omega⟩ with ⟨T9, hT9⟩
  let Tall : Nat := T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8 + T9
  have hdead_after : ∀ t : Nat, t ≥ Tall → B (t + 1) z₀ = false := by
    intro t ht
    have hunif : ∀ dx dy : Int, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        evolve c t (coordAdd z₀ (dx, dy)) = B t z₀ := by
      intro dx dy hx1 hx2 hy1 hy2
      have hdx : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
      have hdy : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
      rcases hdx with rfl | rfl | rfl <;> rcases hdy with rfl | rfl | rfl
      · exact hT1 t (by omega)
      · exact hT2 t (by omega)
      · exact hT3 t (by omega)
      · exact hT4 t (by omega)
      · exact hT5 t (by omega)
      · exact hT6 t (by omega)
      · exact hT7 t (by omega)
      · exact hT8 t (by omega)
      · exact hT9 t (by omega)
    have hstep0 : evolve c (t + 1) z₀ = false :=
      step_uniform_neighborhood (evolve c t) z₀ (B t z₀) hunif
    have hmatch : evolve c (t + 1) z₀ = B (t + 1) z₀ := by
      have h := hT5 (t + 1) (by omega)
      rwa [coordAdd_zero] at h
    rw [← hmatch, hstep0]
  intro t x
  rw [hB_const t x]
  let k : Nat := Tall + 1
  have hpos_kPt : 1 ≤ k * Pt := by
    have : 1 ≤ k := by omega
    exact Nat.mul_le_mul this hPt
  have hge : t + k * Pt - 1 ≥ Tall := by
    have : k ≤ k * Pt := Nat.le_mul_of_pos_right k hPt
    omega
  have hsucc : (t + k * Pt - 1) + 1 = t + k * Pt := by omega
  have hfalse := hdead_after (t + k * Pt - 1) hge
  rw [hsucc, hBt_mul t k z₀] at hfalse
  exact hfalse

/-- **定理 2（随机汤周期晶体/琼脂 IceNine 零概率不存在定理）**：
    设 `A` 是任意非空空间-时间周期晶体或周期琼脂（存在 `Px, Py, Pt > 0` 与活细胞 `A t₀ p₀ = true`），
    则在任意全支撑、ℤ²-平移不变且满足有限指标子格遍历性的随机汤测度 `μ` 下
    （例如所有 `0 < p < 1` 的 i.i.d. `Bernoulli(p)` 随机汤）：
    1. 整个零密度缺陷收敛事件 `ConvergesToCopyWithZeroDensityDefects A` 的测度严格为 **0**；
    2. 对**任意有限种子 `seed`**，触发周期晶体 `A`（即使允许任意 D₄ 旋转、平移、时间相位与
       渐近零密度永久缺陷）的概率严格为 **0**！ -/
theorem no_randomSoup_periodic_iceNine (μ : SublatticeErgodicProb)
    {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A)
    (hnonempty : ∃ (t₀ : Nat) (p₀ : Coord), A t₀ p₀ = true) :
    μ.IsNull (ConvergesToCopyWithZeroDensityDefects A) ∧
    ∀ seed : FiniteSeed,
      μ.IsNull (fun c => MatchesSeed seed c ∧ ConvergesToCopyWithZeroDensityDefects A c) := by
  have hm_orbit : ∀ θ ∈ orbitParams Px Py Pt,
      μ.Measurable (ConvergesToFixed (shiftedTraj A θ.1 θ.2.1 θ.2.2.1 θ.2.2.2)) :=
    fun θ _ => meas_convergesToFixed μ _
  have hm_total : μ.Measurable (ConvergesToCopyWithZeroDensityDefects A) :=
    μ.meas_congr (fun c => (convergesToCopy_iff_finOrbit hper c).symm)
      (μ.meas_list_exists (orbitParams Px Py Pt) hm_orbit)
  have hnull_each : ∀ θ ∈ orbitParams Px Py Pt,
      μ.IsNull (ConvergesToFixed (shiftedTraj A θ.1 θ.2.1 θ.2.2.1 θ.2.2.2)) := by
    intro θ _
    rcases θ with ⟨r, g, vx, vy⟩
    let B : Trajectory := shiftedTraj A r g vx vy
    let P : Nat := Px * Py
    have hP_pos : P > 0 := Nat.mul_pos hper.1 hper.2.1
    have hPt_pos : Pt > 0 := hper.2.2.1
    have hBper := shiftedTraj_periodic_P hper r g vx vy
    have hBt : ∀ t x, B (t + Pt) x = B t x := by
      intro t x
      dsimp only [B, shiftedTraj]
      have heq : (t + Pt) + r = (t + r) + Pt := by omega
      rw [heq, hper.2.2.2.2.2]
    have hmB : μ.Measurable (ConvergesToFixed B) := meas_convergesToFixed μ B
    have hinvX : ∀ c, ConvergesToFixed B (translate ((P : Int), 0) c) ↔ ConvergesToFixed B c :=
      fun c => convergesToFixed_translate_iff hBper.1 c
    have hinvY : ∀ c, ConvergesToFixed B (translate (0, (P : Int)) c) ↔ ConvergesToFixed B c :=
      fun c => convergesToFixed_translate_iff hBper.2 c
    rcases μ.sublattice_ergodic P P hP_pos hP_pos hmB hinvX hinvY with hnull | hfull
    · exact hnull
    · exfalso
      have hfullX : μ.IsFull (fun c => ConvergesToFixed B (translate (1, 0) c)) :=
        μ.full_translate (1, 0) hmB hfull
      have hfullY : μ.IsFull (fun c => ConvergesToFixed B (translate (0, 1) c)) :=
        μ.full_translate (0, 1) hmB hfull
      rcases μ.full_inter3_nonempty hmB (μ.meas_translate (1, 0) hmB) (μ.meas_translate (0, 1) hmB)
          hfull hfullX hfullY with ⟨c, hc0, hc1, hc2⟩
      have hBdead : ∀ t x, B t x = false :=
        periodic_traj_dead_of_unit_shift_witness hP_pos hPt_pos hBper.1 hBper.2 hBt hc0 hc1 hc2
      rcases hnonempty with ⟨t₀, p₀, hlive⟩
      -- 找到使 `B s x = A t₀ p₀` 的时刻 `s` 与坐标 `x`
      let s : Nat := t₀ + (r + 1) * Pt - r
      let x : Coord := g.inv.apply (coordSub p₀ ((vx : Int), (vy : Int)))
      have hfalse := hBdead s x
      dsimp only [B, shiftedTraj] at hfalse
      have hs_eq : s + r = t₀ + (r + 1) * Pt := by
        have : r + 1 ≤ (r + 1) * Pt := Nat.le_mul_of_pos_right (r + 1) hPt_pos
        dsimp only [s]; omega
      have hx_eq : coordAdd (g.apply x) ((vx : Int), (vy : Int)) = p₀ := by
        dsimp only [x]
        rw [D4.apply_inv_right, coordAdd_sub_cancel]
      rw [hs_eq, hx_eq, periodic_shift_t hper] at hfalse
      rw [hlive] at hfalse
      cases hfalse
  have hnull_total : μ.IsNull (ConvergesToCopyWithZeroDensityDefects A) :=
    μ.null_congr (fun c => (convergesToCopy_iff_finOrbit hper c).symm)
      (μ.null_list_exists (orbitParams Px Py Pt) hm_orbit hnull_each)
  refine ⟨hnull_total, fun seed => ?_⟩
  exact μ.null_mono (μ.meas_and (μ.meas_matchesSeed seed) hm_total) hm_total
    (fun _ h => h.2) hnull_total

/-- **推论（随机汤非空周期静物晶体无 IceNine）**：
    任何非空空间周期静物（例如棋盘格、条纹、无限 `2×2` 方块晶格等）均无法作为随机汤 IceNine 的目标。 -/
theorem no_randomSoup_periodic_stillLife_iceNine (μ : SublatticeErgodicProb)
    {Px Py : Nat} {g : Grid}
    (hPx : Px > 0) (hPy : Py > 0)
    (hgx : ∀ p, g (coordAdd p ((Px : Int), 0)) = g p)
    (hgy : ∀ p, g (coordAdd p (0, (Py : Int))) = g p)
    (hnonempty : ∃ p₀ : Coord, g p₀ = true) :
    μ.IsNull (ConvergesToCopyWithZeroDensityDefects (fun _ => g)) ∧
    ∀ seed : FiniteSeed,
      μ.IsNull (fun c => MatchesSeed seed c ∧
        ConvergesToCopyWithZeroDensityDefects (fun _ => g) c) := by
  rcases hnonempty with ⟨p₀, hp₀⟩
  exact no_randomSoup_periodic_iceNine μ
    ⟨hPx, hPy, by omega, fun _ p => hgx p, fun _ p => hgy p, fun _ _ => rfl⟩
    ⟨0, p₀, hp₀⟩

/-! ### 第五部分：随机汤多晶零密度晶界周期晶体 IceNine 零概率不存在定理 -/

/-- 补充 σ-次可加性与平移零密度期望引理（Fubini + 有界收敛定理的直接推论）的遍历测度接口。
    对任意 `0 < p < 1`，标准独立同分布 `Bernoulli(p)` 乘积测度均严格满足全部条件：
    1. `null_iUnion`：可数个可测零测集的并仍为零测；
    2. `null_of_ae_zeroDensity_shift`：若可测事件 `G` 几乎处处满足移位坏点集
       `{x | G (translate x c)}` 具有渐近密度 `0`，则由平移不变性与有界收敛定理必有 `μ(G) = 0`。 -/
structure ShiftZeroDensityProb extends SublatticeErgodicProb where
  /-- 测度的可数次可加性（可数个零测可测集的并仍为零测）。 -/
  null_iUnion : ∀ {F : Nat → Grid → Prop},
    (∀ n, Measurable (F n)) → (∀ n, IsNull (F n)) →
    IsNull (fun c => ∃ n : Nat, F n c)
  /-- 平移不变测度的零密度期望定理（Fubini + 有界收敛定理）：
      若几乎处处 `c` 使得 `{x ∈ ℤ² | G (translate x c)}` 的渐近密度为 0，则 `μ(G) = 0`。 -/
  null_of_ae_zeroDensity_shift : ∀ {G : Grid → Prop},
    Measurable G →
    toSublatticeErgodicProb.IsFull (fun c => HasZeroDensity (fun x => G (translate x c))) →
    IsNull G

/-- 单盒洁净收敛谓词：对于固定规范参数 `θ`，格局 `c` 在正方形 `[-K, K]²` 内全部格点逐点收敛于 `shiftedTraj A θ`。 -/
private def CleanBoxFor (A : Trajectory) (θ : Nat × D4 × Nat × Nat) (K : Nat) (c : Grid) : Prop :=
  ∀ δ ∈ boxCoords K, ∃ T : Nat, ∀ t : Nat, t ≥ T →
    evolve c t δ = shiftedTraj A θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 t δ

/-- 格局 `c` 在原点方框 `[-K, K]²` 内洁净收敛于周期晶体 `A` 的某个规范轨道拷贝。 -/
def GoodBoxAt (A : Trajectory) (Px Py Pt K : Nat) (c : Grid) : Prop :=
  ∃ θ ∈ orbitParams Px Py Pt, CleanBoxFor A θ K c

/-- 随机汤多晶零密度晶界收敛事件（任意多乃至无穷多晶畴 + 零密度晶界/位错/缺陷）。 -/
def ConvergesToPolycrystallineZeroDensity (A : Trajectory) (c : Grid) : Prop :=
  ∃ (ι : Type) (D : PolycrystallineDecomposition ι) (E : Coord → Prop),
    HasZeroDensity (fun x => E x ∨ IsGrainBoundary D.grain x) ∧
    ∀ x : Coord, ¬ E x →
      ∃ T : Nat, ∀ t : Nat, t ≥ T →
        evolve c (t + D.phi1 (D.grain x)) x =
          A (t + D.phi2 (D.grain x))
            (coordAdd ((D.sym (D.grain x)).apply x) (D.shift (D.grain x)))

/-- 多晶零密度晶界收敛事件的显式 Borel 外包（无需对晶畴指标集 `ι` 量化，自动 Borel 可测）：
    对每个盒半径 `K`，不满足 `GoodBoxAt A Px Py Pt K (translate x c)` 的中心 `x` 渐近密度为 `0`。 -/
def PolycrystallinePeriodicHull (Px Py Pt : Nat) (A : Trajectory) (c : Grid) : Prop :=
  ∀ K : Nat, HasZeroDensity (fun x => ¬ GoodBoxAt A Px Py Pt K (translate x c))

private theorem meas_goodBoxAt (μ : SublatticeErgodicProb) (A : Trajectory) (Px Py Pt K : Nat) :
    μ.Measurable (GoodBoxAt A Px Py Pt K) := by
  apply μ.meas_list_exists (orbitParams Px Py Pt)
  intro θ _
  apply μ.meas_list_forall (boxCoords K)
  intro δ _
  apply μ.meas_iUnion; intro T
  apply μ.meas_iInter; intro t
  apply μ.meas_imp_const (t ≥ T)
  exact μ.meas_evolve_cell t δ (shiftedTraj A θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 t δ)

private theorem meas_polycrystallinePeriodicHull (μ : SublatticeErgodicProb)
    (Px Py Pt : Nat) (A : Trajectory) :
    μ.Measurable (PolycrystallinePeriodicHull Px Py Pt A) := by
  apply μ.meas_iInter; intro K
  apply μ.meas_hasZeroDensity (P := fun x c => ¬ GoodBoxAt A Px Py Pt K (translate x c))
  intro x
  exact μ.meas_compl (μ.meas_translate x (meas_goodBoxAt μ A Px Py Pt K))

/-- 单晶参数模 `(Pt, Px, Py)` 化归引理：将任意 `(φ₁, φ₂, g, v)` 映为有限轨道列表中的规范参数 `θ`。 -/
private theorem reduce_param_mod {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A) (φ₁ φ₂ : Nat) (g : D4) (v : Coord) :
    ∃ θ ∈ orbitParams Px Py Pt,
      ∀ (t : Nat) (δ : Coord), t ≥ φ₁ →
        A ((t - φ₁) + φ₂) (coordAdd (g.apply δ) v) =
          shiftedTraj A θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 t δ := by
  rcases hper with ⟨hPx, hPy, hPt, hpx, hpy, hpt⟩
  have hper' : IsSpaceTimePeriodic Px Py Pt A := ⟨hPx, hPy, hPt, hpx, hpy, hpt⟩
  rcases v with ⟨vx, vy⟩
  let r : Nat := (φ₂ + Pt - (φ₁ % Pt)) % Pt
  let rx : Nat := (vx % (Px : Int)).toNat
  let ry : Nat := (vy % (Py : Int)).toNat
  have hr : r < Pt := Nat.mod_lt _ hPt
  have hrx_nonneg : 0 ≤ vx % (Px : Int) := Int.emod_nonneg vx (by omega)
  have hrx_lt : vx % (Px : Int) < (Px : Int) := Int.emod_lt_of_pos vx (by omega)
  have hry_nonneg : 0 ≤ vy % (Py : Int) := Int.emod_nonneg vy (by omega)
  have hry_lt : vy % (Py : Int) < (Py : Int) := Int.emod_lt_of_pos vy (by omega)
  have hrx : rx < Px := by dsimp only [rx]; omega
  have hry : ry < Py := by dsimp only [ry]; omega
  refine ⟨(r, g, rx, ry), mem_orbitParams hr hrx hry, ?_⟩
  intro t δ ht
  dsimp only [shiftedTraj]
  have hmod_t : ((t - φ₁) + φ₂) % Pt = (t + r) % Pt := by
    have hφ1_lt : φ₁ % Pt < Pt := Nat.mod_lt φ₁ hPt
    have hdiv : Pt * (φ₁ / Pt) + φ₁ % Pt = φ₁ := Nat.div_add_mod φ₁ Pt
    have heq_sum : ((t - φ₁) + φ₂) + (φ₁ / Pt + 1) * Pt = t + (φ₂ + Pt - (φ₁ % Pt)) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (φ₁ / Pt) Pt]
      omega
    have h1 : ((t - φ₁) + φ₂) % Pt = (t + (φ₂ + Pt - (φ₁ % Pt))) % Pt := by
      rw [← heq_sum, Nat.add_mul_mod_self_right]
    have h2 : (t + r) % Pt = (t + (φ₂ + Pt - (φ₁ % Pt))) % Pt := by
      dsimp only [r]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    omega
  rw [periodic_t_of_mod_eq hper' hmod_t]
  have hrx_eq : (rx : Int) = vx % (Px : Int) := by dsimp only [rx]; omega
  have hry_eq : (ry : Int) = vy % (Py : Int) := by dsimp only [ry]; omega
  have hdivx : (Px : Int) * (vx / (Px : Int)) + (rx : Int) = vx := by
    rw [hrx_eq]; exact Int.mul_ediv_add_emod vx (Px : Int)
  have hdivy : (Py : Int) * (vy / (Py : Int)) + (ry : Int) = vy := by
    rw [hry_eq]; exact Int.mul_ediv_add_emod vy (Py : Int)
  have hcoord : coordAdd (g.apply δ) (vx, vy) =
      coordAdd (coordAdd (coordAdd (g.apply δ) ((rx : Int), (ry : Int)))
        ((vx / (Px : Int)) * (Px : Int), 0)) (0, (vy / (Py : Int)) * (Py : Int)) := by
    rcases g.apply δ with ⟨gx, gy⟩
    apply Prod.ext
    · dsimp only [coordAdd]; rw [Int.mul_comm]; omega
    · dsimp only [coordAdd]; rw [Int.mul_comm]; omega
  rw [hcoord, periodic_shift_y hper', periodic_shift_x hper']

/-- 包含定理：每个多晶零密度晶界收敛格局必然落入显式 Borel 外包 `PolycrystallinePeriodicHull` 内！ -/
theorem polycrystalline_implies_hull {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A) {c : Grid}
    (hpoly : ConvergesToPolycrystallineZeroDensity A c) :
    PolycrystallinePeriodicHull Px Py Pt A c := by
  rcases hpoly with ⟨ι, D, E, hzd, hconv⟩
  intro K
  let BadG : Coord → Prop := fun p => E p ∨ IsGrainBoundary D.grain p
  have hFat : HasZeroDensity (fun x => ∃ δ ∈ boxCoords K, BadG (coordAdd x δ)) :=
    hasZeroDensity_finTranslateUnion hzd (boxCoords K)
  apply hasZeroDensity_mono _ hFat
  intro x hnotgood
  exact Classical.byContradiction fun hnotfat => hnotgood (by
    have hclean_gb : ∀ δ : Coord, InBox K δ → ¬ IsGrainBoundary D.grain (coordAdd x δ) := by
      intro δ hδ hgb
      exact hnotfat ⟨δ, (mem_boxCoords_iff K δ).mpr hδ, Or.inr hgb⟩
    have hsame : ∀ δ : Coord, InBox K δ → D.grain (coordAdd x δ) = D.grain x :=
      clean_box_single_grain hclean_gb
    let i : ι := D.grain x
    let v_eff : Coord := coordAdd ((D.sym i).apply x) (D.shift i)
    rcases reduce_param_mod hper (D.phi1 i) (D.phi2 i) (D.sym i) v_eff with ⟨θ, hθmem, hθeq⟩
    refine ⟨θ, hθmem, ?_⟩
    intro δ hδmem
    have hδ : InBox K δ := (mem_boxCoords_iff K δ).mp hδmem
    have hnotE : ¬ E (coordAdd x δ) := fun hE => hnotfat ⟨δ, hδmem, Or.inl hE⟩
    rcases hconv (coordAdd x δ) hnotE with ⟨T, hT⟩
    have hgi : D.grain (coordAdd x δ) = i := hsame δ hδ
    refine ⟨T + D.phi1 i, ?_⟩
    intro t ht
    rw [evolve_translate]
    have hstep := hT (t - D.phi1 i) (by omega)
    rw [hgi] at hstep
    have hsub : (t - D.phi1 i) + D.phi1 i = t := by omega
    rw [hsub] at hstep
    have hcomm : coordAdd δ x = coordAdd x δ := by
      rcases δ with ⟨dx, dy⟩; rcases x with ⟨xx, xy⟩
      apply Prod.ext <;> dsimp only [coordAdd] <;> omega
    rw [hcomm, hstep]
    have hcoord_eq : coordAdd ((D.sym i).apply (coordAdd x δ)) (D.shift i) =
        coordAdd ((D.sym i).apply δ) v_eff := by
      dsimp only [v_eff]
      rw [D4.apply_add]
      rcases (D.sym i).apply x with ⟨ax, ay⟩
      rcases (D.sym i).apply δ with ⟨bx, by'⟩
      rcases D.shift i with ⟨sx, sy⟩
      apply Prod.ext <;> dsimp only [coordAdd] <;> omega
    rw [hcoord_eq]
    exact hθeq t δ (by omega))

/-- 有限轨道单调鸽巢引理：若对任意盒半径 `K` 存在有限列表 `L` 中的参数 `θ` 使单调递减谓词 `Q θ K` 成立，
    则必存在单一参数 `θ ∈ L` 对一切 `K : Nat` 成立。 -/
private theorem exists_param_all_K {α : Type} (L : List α) (Q : α → Nat → Prop)
    (hmono : ∀ θ K₁ K₂, K₁ ≤ K₂ → Q θ K₂ → Q θ K₁)
    (hall : ∀ K : Nat, ∃ θ ∈ L, Q θ K) :
    ∃ θ ∈ L, ∀ K : Nat, Q θ K := by
  induction L with
  | nil =>
    rcases hall 0 with ⟨_, hmem, _⟩
    cases hmem
  | cons x xs ih =>
    by_cases hx : ∀ K : Nat, Q x K
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · have hex : ∃ K₀ : Nat, ¬ Q x K₀ := Classical.byContradiction fun h =>
        hx (fun K => Classical.byContradiction fun hn => h ⟨K, hn⟩)
      rcases hex with ⟨K₀, hK₀⟩
      have hrest : ∀ K : Nat, ∃ θ ∈ xs, Q θ K := by
        intro K
        rcases hall (K + K₀) with ⟨θ, hmem, hQ⟩
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hxs
        · exact False.elim (hK₀ (hmono θ K₀ (K + K₀) (by omega) hQ))
        · exact ⟨θ, hxs, hmono θ K (K + K₀) (by omega) hQ⟩
      rcases ih hrest with ⟨θ, hxs, hQ⟩
      exact ⟨θ, List.mem_cons_of_mem x hxs, hQ⟩

/-- 若 `c` 对所有盒半径 `K` 满足 `GoodBoxAt A Px Py Pt K c`，
    则 `c` 在全平面 `ℤ²` 上无缺陷地单晶收敛到某个规范拷贝 `shiftedTraj A θ`！ -/
private theorem all_goodBoxAt_implies_singleCrystal {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A) {c : Grid}
    (hall : ∀ K : Nat, GoodBoxAt A Px Py Pt K c) :
    ConvergesToCopyWithZeroDensityDefects A c := by
  have hmono : ∀ θ K₁ K₂, K₁ ≤ K₂ → CleanBoxFor A θ K₂ c → CleanBoxFor A θ K₁ c := by
    intro θ K₁ K₂ hle h2 δ hδ
    apply h2 δ
    have hbox1 : InBox K₁ δ := (mem_boxCoords_iff K₁ δ).mp hδ
    have hbox2 : InBox K₂ δ := by
      rcases hbox1 with ⟨a, b, c1, d⟩; refine ⟨by omega, by omega, by omega, by omega⟩
    exact (mem_boxCoords_iff K₂ δ).mpr hbox2
  rcases exists_param_all_K (orbitParams Px Py Pt) (fun θ K => CleanBoxFor A θ K c) hmono hall with
    ⟨θ, hθmem, hθall⟩
  rw [convergesToCopy_iff_finOrbit hper]
  refine ⟨θ, hθmem, ?_⟩
  rw [convergesToFixed_iff_exists_zeroDensity]
  refine ⟨fun _ => False, hasZeroDensity_false, ?_⟩
  intro x _
  let K : Nat := max x.1.natAbs x.2.natAbs
  have hxK : InBox K x := by
    simp only [InBox, K]
    refine ⟨by omega, by omega, by omega, by omega⟩
  exact hθall K x ((mem_boxCoords_iff K x).mpr hxK)

/-- **定理 3（随机汤多晶零密度晶界周期晶体 IceNine 零概率不存在定理）**：
    设 `A` 为任意非空空间-时间周期晶体/琼脂，`μ` 为任意满足 `ShiftZeroDensityProb` 的随机汤测度
    （包含所有 `0 < p < 1` 的 i.i.d. `Bernoulli(p)` 随机汤）。
    则即使允许任意多（乃至无穷多）错位晶畴与渐近密度为 0 的永久晶界、位错及缺陷，
    多晶收敛事件 `ConvergesToPolycrystallineZeroDensity A` 也完全包含在测度严格为 **0** 的
    Borel 外包 `PolycrystallinePeriodicHull Px Py Pt A` 内！
    特别地，对任意有限种子 `seed`，`MatchesSeed seed ∧ PolycrystallinePeriodicHull Px Py Pt A`
    的概率严格为 **0**！ -/
theorem no_randomSoup_polycrystalline_periodic_iceNine (μ : ShiftZeroDensityProb)
    {Px Py Pt : Nat} {A : Trajectory}
    (hper : IsSpaceTimePeriodic Px Py Pt A)
    (hnonempty : ∃ (t₀ : Nat) (p₀ : Coord), A t₀ p₀ = true) :
    (∀ c : Grid, ConvergesToPolycrystallineZeroDensity A c →
      PolycrystallinePeriodicHull Px Py Pt A c) ∧
    μ.IsNull (PolycrystallinePeriodicHull Px Py Pt A) ∧
    ∀ seed : FiniteSeed,
      μ.IsNull (fun c => MatchesSeed seed c ∧ PolycrystallinePeriodicHull Px Py Pt A c) := by
  let μ0 := μ.toSublatticeErgodicProb
  have hm_hull : μ0.Measurable (PolycrystallinePeriodicHull Px Py Pt A) :=
    meas_polycrystallinePeriodicHull μ0 Px Py Pt A
  have hnull_hull : μ0.IsNull (PolycrystallinePeriodicHull Px Py Pt A) := by
    exact Classical.byContradiction fun hpos => by
      have hfull_K : ∀ K : Nat, μ0.IsNull (fun c => ¬ GoodBoxAt A Px Py Pt K c) := by
        intro K
        let Z_K : Grid → Prop := fun c => HasZeroDensity (fun x => ¬ GoodBoxAt A Px Py Pt K (translate x c))
        have hm_G : μ0.Measurable (fun c => ¬ GoodBoxAt A Px Py Pt K c) :=
          μ0.meas_compl (meas_goodBoxAt μ0 A Px Py Pt K)
        have hm_ZK : μ0.Measurable Z_K :=
          μ0.meas_hasZeroDensity (P := fun x c => ¬ GoodBoxAt A Px Py Pt K (translate x c))
            (fun x => μ0.meas_translate x hm_G)
        have hinv_ZK : ∀ (v : Coord) (c : Grid), Z_K (translate v c) ↔ Z_K c := by
          intro v c
          have htr : ∀ x : Coord, translate x (translate v c) = translate (coordAdd x v) c := by
            intro x; funext p
            simp only [translate]
            congr 1
            rcases p with ⟨px, py⟩; rcases x with ⟨xx, xy⟩; rcases v with ⟨vx, vy⟩
            apply Prod.ext <;> dsimp only [coordAdd] <;> omega
          have heq_pred : (fun x => ¬ GoodBoxAt A Px Py Pt K (translate x (translate v c))) =
              (fun x => ¬ GoodBoxAt A Px Py Pt K (translate (coordAdd x v) c)) := by
            funext x; rw [htr x]
          constructor
          · intro h
            dsimp only [Z_K] at h ⊢
            rw [heq_pred] at h
            have hback := hasZeroDensity_translate (coordNeg v) h
            apply hasZeroDensity_mono _ hback
            intro x hx
            have hcancel : coordAdd (coordAdd x (coordNeg v)) v = x := by
              rcases x with ⟨xx, xy⟩; rcases v with ⟨vx, vy⟩
              apply Prod.ext <;> dsimp only [coordAdd, coordNeg] <;> omega
            rwa [hcancel]
          · intro h
            dsimp only [Z_K] at h ⊢
            rw [heq_pred]
            exact hasZeroDensity_translate v h
        have h01 := μ0.sublattice_ergodic 1 1 (by omega) (by omega) hm_ZK (hinv_ZK (1, 0)) (hinv_ZK (0, 1))
        have hfull_ZK : μ0.IsFull Z_K := by
          rcases h01 with hnull | hfull
          · exfalso
            exact hpos (μ0.null_mono hm_hull hm_ZK (fun c hc => hc K) hnull)
          · exact hfull
        exact μ.null_of_ae_zeroDensity_shift hm_G hfull_ZK
      have hnull_any : μ0.IsNull (fun c => ∃ K : Nat, ¬ GoodBoxAt A Px Py Pt K c) :=
        μ.null_iUnion (fun K => μ0.meas_compl (meas_goodBoxAt μ0 A Px Py Pt K)) hfull_K
      have hm_any : μ0.Measurable (fun c => ∃ K : Nat, ¬ GoodBoxAt A Px Py Pt K c) :=
        μ0.meas_iUnion (fun K => μ0.meas_compl (meas_goodBoxAt μ0 A Px Py Pt K))
      have hnull_single := (no_randomSoup_periodic_iceNine μ0 hper hnonempty).1
      have hm_single : μ0.Measurable (ConvergesToCopyWithZeroDensityDefects A) :=
        μ0.meas_congr (fun c => (convergesToCopy_iff_finOrbit hper c).symm)
          (μ0.meas_list_exists (orbitParams Px Py Pt) (fun θ _ => meas_convergesToFixed μ0 _))
      have hunion := μ0.null_union hm_any hm_single hnull_any hnull_single
      apply μ0.not_null_true
      apply μ0.null_mono μ0.meas_true (μ0.meas_or hm_any hm_single) _ hunion
      intro c _
      by_cases hall : ∀ K : Nat, GoodBoxAt A Px Py Pt K c
      · exact Or.inr (all_goodBoxAt_implies_singleCrystal hper hall)
      · exact Or.inl (Classical.byContradiction fun hnot => hall (fun K =>
          Classical.byContradiction fun hbad => hnot ⟨K, hbad⟩))
  refine ⟨fun _ hpoly => polycrystalline_implies_hull hper hpoly, hnull_hull, fun seed => ?_⟩
  exact μ0.null_mono (μ0.meas_and (μ0.meas_matchesSeed seed) hm_hull) hm_hull
    (fun _ h => h.2) hnull_hull

/-! ### 第六部分：随机汤遍历对偶三角定理（黑洞 ⇒ 概率 1 灭绝；超稳定 ⇒ 概率 0 灭绝） -/

/-- **定理 4A（黑洞模式 ⇒ 任意遍历随机汤概率 1 处处灭绝）**：
    若标准 B3/S23 中存在任意有限对抗性黑洞模式 `seed`，则对**每一个**满足
    `SublatticeErgodicProb` 的随机汤测度 `μ`（包含一切 `0 < p < 1`，乃至 `p = 10⁻¹⁰⁰⁰`
    的 i.i.d. `Bernoulli(p)` 随机汤），未加种子的纯随机汤必然以概率 **1** 处处最终消亡！ -/
theorem blackHole_implies_randomSoup_full_extinction (μ : SublatticeErgodicProb)
    {seed : FiniteSeed} (hbh : IsBlackHolePattern seed) :
    μ.IsFull (fun c => EventuallyDeadEverywhere (evolve c)) := by
  apply (randomSoup_vacuum_zero_one_law μ seed).1.mp
  intro hnull
  apply μ.not_null_seed seed
  exact μ.null_mono (μ.meas_matchesSeed seed)
    (μ.meas_and (μ.meas_matchesSeed seed) μ.meas_eventuallyDeadEverywhere)
    (fun c hc => ⟨hc, hbh c hc⟩) hnull

/-- **定理 4B（超稳定构型 ⇒ 任意遍历随机汤概率 0 处处灭绝）**：
    若标准 B3/S23 中存在任意有限广义超稳定构型 `seed`，则对**每一个**满足
    `SublatticeErgodicProb` 的随机汤测度 `μ`，纯随机汤处处最终消亡的概率严格为 **0**！ -/
theorem superstable_implies_randomSoup_zero_extinction (μ : SublatticeErgodicProb)
    {seed : FiniteSeed} (hss : IsSuperstablePattern seed) :
    μ.IsNull (fun c => EventuallyDeadEverywhere (evolve c)) := by
  have hm_vac : μ.Measurable (fun c => EventuallyDeadEverywhere (evolve c)) :=
    μ.meas_eventuallyDeadEverywhere
  have hinv : ∀ (v : Coord) (c : Grid),
      EventuallyDeadEverywhere (evolve (translate v c)) ↔ EventuallyDeadEverywhere (evolve c) := by
    intro v c
    constructor
    · intro h p
      rcases h (coordSub p v) with ⟨S, hS⟩
      refine ⟨S, fun t ht => ?_⟩
      have h1 := hS t ht
      rw [evolve_translate] at h1
      have heq : coordAdd (coordSub p v) v = p := coordAdd_sub_cancel p v
      rwa [heq] at h1
    · intro h p
      rcases h (coordAdd p v) with ⟨S, hS⟩
      refine ⟨S, fun t ht => ?_⟩
      rw [evolve_translate]
      exact hS t ht
  rcases μ.sublattice_ergodic 1 1 (by omega) (by omega) hm_vac (hinv (1, 0)) (hinv (0, 1)) with
    hnull | hfull
  · exact hnull
  · exfalso
    apply μ.not_null_seed seed
    apply μ.null_mono (μ.meas_matchesSeed seed) (μ.meas_compl hm_vac) _ hfull
    intro c hc hdead
    rcases hss c hc with ⟨p, hp⟩
    rcases hdead p with ⟨S, hS⟩
    rcases hp S with ⟨t, ht, hlive⟩
    rw [hS t ht] at hlive
    cases hlive

/-- **推论（随机汤 0-1 取值严格蕴含黑洞或超稳定构型不存在）**：
    只要对哪怕**某一个**遍历随机汤测度 `μ`（例如任意单个 `p ∈ (0, 1)` 的 `Bernoulli(p)`）：
    - 证明纯随机汤不以概率 1 全灭，即自动推出标准 `B3/S23` **不存在任何对抗性黑洞模式**；
    - 证明纯随机汤以正概率（即概率 1）全灭，即自动推出标准 `B3/S23` **不存在任何超稳定构型**。 -/
theorem randomSoup_survival_refutes_blackHole (μ : SublatticeErgodicProb)
    (hsurv : ¬ μ.IsFull (fun c => EventuallyDeadEverywhere (evolve c))) :
    ¬ ∃ seed : FiniteSeed, IsBlackHolePattern seed := by
  rintro ⟨seed, hbh⟩
  exact hsurv (blackHole_implies_randomSoup_full_extinction μ hbh)

theorem randomSoup_extinction_refutes_superstable (μ : SublatticeErgodicProb)
    (hext : ¬ μ.IsNull (fun c => EventuallyDeadEverywhere (evolve c))) :
    ¬ ∃ seed : FiniteSeed, IsSuperstablePattern seed := by
  rintro ⟨seed, hss⟩
  exact hext (superstable_implies_randomSoup_zero_extinction μ hss)

end IceNineLife


