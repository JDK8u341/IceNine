/-
  FiniteCornerEngine.lean

  有限角点与偶中心 `D₄` 零信任决策树校验引擎的纯计算核（全步零元组打包 240-位三值 SWAR 版）：
  - 每个三值棋盘打包为单个 `Nat`：`ones` 存于低 240 位 `[0..239]`，`zeros` 存于高 240 位 `[256..495]`；
  - 第 1 步单点翻转灵敏度（`fcBuildStep1SwarPacked`）与第 `2..T` 步光锥推进（`swarTriStepPacked`）
    全部采用零元组位并行 GMP 位运算，彻底消除逐格 `testBit` 与 `Prod.fst/snd` 指数重算！
-/

import IceNineLife.GameOfLife
import IceNineLife.SwarBitboard
import IceNineLife.SwarTriBitboard
import IceNineLife.FiniteCornerCert

namespace IceNineLife

def fcBitK (n i : Nat) : Bool :=
  Nat.testBit n i

def fcSetBit (n i : Nat) : Nat :=
  n ||| (1 <<< i)

def fcCornerLeft : CornerTree → CornerTree
  | .br _ _ l _ => l
  | t => t

def fcCornerRight : CornerTree → CornerTree
  | .br _ _ _ r => r
  | t => t

/-- `16 × 15` SWAR 位板常量（坐标框 `[-8, 7] × [-8, 6]`，共 240 位，`shift = 256`）。 -/
def fcFullMask : Nat := 1766847064778384329583297500742918515827483896875618958121606201292619775
def fcActiveMask : Nat := 13479356259950528168338436199607617588348129612405041549032439021568
def fcHalfPlaneZeros : Nat := 87112285931760246646623899502532662132735
def fcBit00 : Nat := 87112285931760246646623899502532662132736

def fcHalfPlanePacked : Nat := fcHalfPlaneZeros <<< 256
def fcInitLivePacked : Nat := fcBit00 ||| fcHalfPlanePacked

/-- 角点局部 65-位索引映射到 `16 × 15` SWAR 棋盘位编号：`i ∈ [0, 64] ↔ (-6 + i%13, i/13)`。 -/
def fcCornerSwarIdx (i : Nat) : Nat :=
  (i / 13 + 8) * 16 + (i % 13 + 2)

/-- 光锥掩码：以 `(ex, -1)`（`ex0 = false` 表 `ex = -1`，`ex0 = true` 表 `ex = 0`）为中心、半径 `t ∈ [1..5]`。 -/
def fcConeMask (ex0 : Bool) (t : Nat) : Nat :=
  if !ex0 then
    match t with
    | 1 => 152448826565067272040759829033695339085824
    | 2 => 22122676802201200806562205764860604223491932160
    | 3 => 2969816642862102464507668763990069868555671179362304
    | 4 => 391558585401094849508822875746897692973623680572202156032
    | _ => 51397693275906138220664101879833623006022130418126771116310528
  else
    match t with
    | 1 => 304897653130134544081519658067390678171648
    | 2 => 44245353604402401613124411529721208446983864320
    | 3 => 5939633285724204929015337527980139737111342358724608
    | 4 => 783117170802189699017645751493795385947247361144404312064
    | _ => 102795386551812276441328203759667246012044260836253542232621056

def fcConePacked (ex0 : Bool) (t : Nat) : Nat :=
  let c := fcConeMask ex0 t
  c ||| (c <<< 256)

def fcNotConePacked (ex0 : Bool) (t : Nat) : Nat :=
  let nc := fcFullMask ^^^ fcConeMask ex0 t
  nc ||| (nc <<< 256)

def fcReadPacked (st k : Nat) : Nat :=
  if st.testBit k then 1 else if st.testBit (256 + k) then 0 else 2

def triRuleC (c minN maxN : Nat) : Nat :=
  let canT :=
    (c != 0 && (Nat.ble minN 2 && Nat.ble 2 maxN || Nat.ble minN 3 && Nat.ble 3 maxN)) ||
    (c != 1 && (Nat.ble minN 3 && Nat.ble 3 maxN))
  let canF :=
    (c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) ||
    (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))
  if canT && !canF then 1 else if !canT && canF then 0 else 2

/-- 单格位板三值单步（将 `(mn, mx)` 打包为 `mn + 16 * mx`）：专供 `.st` 叶判定。 -/
def fcTriStepAtPacked (st k : Nat) : Nat :=
  let c := fcReadPacked st k
  let addP (acc j : Nat) : Nat :=
    if st.testBit j then acc + 17
    else if st.testBit (256 + j) then acc
    else acc + 16
  let b0 := addP 0  (k - 17)
  let b1 := addP b0 (k - 16)
  let b2 := addP b1 (k - 15)
  let b3 := addP b2 (k - 1)
  let b4 := addP b3 (k + 1)
  let b5 := addP b4 (k + 15)
  let b6 := addP b5 (k + 16)
  let b7 := addP b6 (k + 17)
  triRuleC c (b7 &&& 15) (b7 >>> 4)

/-- **全位并行 SWAR 第 1 步灵敏度翻转引擎**：
    在 `g₀(ex, -1) = false` 已知下，一次性用纯 GMP 位运算对 `3×3` 光锥全部 9 格同步求取
    灵敏度增强后的三值状态并检测局部矛盾（返回 `none` 表矛盾，返回 `some st1'` 表新打包位板）！ -/
def fcBuildStep1SwarPacked (st0 st1 : Nat) (ex0 : Bool) : Option Nat :=
  let k0 : Nat := if ex0 then 120 else 119
  let selfM : Nat := 1 <<< k0
  let cone1 : Nat := fcConeMask ex0 1
  let nbrM  : Nat := cone1 ^^^ selfM
  -- 强制将 k0 在 st0 中置为必死（与 g(ex,-1)=false 一致），使 8 邻格计数自动排除 k0！
  let o := (st0 &&& fcFullMask) &&& (fcFullMask ^^^ selfM)
  let z := ((st0 >>> 256) &&& fcFullMask) ||| selfM
  let canBe1 := fcFullMask ^^^ z
  let canBe0 := fcFullMask ^^^ o
  -- 8 邻域位并行计数（o -> minN，canBe1 -> maxN）
  let nw := o >>> 17; let n := o >>> 16; let ne := o >>> 15
  let w := o >>> 1; let e := o <<< 1
  let sw := o <<< 15; let s := o <<< 16; let se := o <<< 17
  let x1 := nw ^^^ n; let s1 := x1 ^^^ ne; let c1 := (nw &&& n) ||| (x1 &&& ne)
  let x2 := w ^^^ e;  let s2 := x2 ^^^ sw; let c2 := (w &&& e)  ||| (x2 &&& sw)
  let s3 := s ^^^ se; let c3 := s &&& se
  let x4 := s1 ^^^ s2; let n0 := x4 ^^^ s3; let ca := (s1 &&& s2) ||| (x4 &&& s3)
  let x5 := c1 ^^^ c2; let s5 := x5 ^^^ c3; let d1 := (c1 &&& c2) ||| (x5 &&& c3)
  let n1 := s5 ^^^ ca; let d2 := s5 &&& ca
  let n23 := d1 ||| d2
  let nw' := canBe1 >>> 17; let n' := canBe1 >>> 16; let ne' := canBe1 >>> 15
  let w' := canBe1 >>> 1; let e' := canBe1 <<< 1
  let sw' := canBe1 <<< 15; let s' := canBe1 <<< 16; let se' := canBe1 <<< 17
  let x1' := nw' ^^^ n'; let s1' := x1' ^^^ ne'; let c1' := (nw' &&& n') ||| (x1' &&& ne')
  let x2' := w' ^^^ e';  let s2' := x2' ^^^ sw'; let c2' := (w' &&& e')  ||| (x2' &&& sw')
  let s3' := s' ^^^ se'; let c3' := s' &&& se'
  let x4' := s1' ^^^ s2'; let m0 := x4' ^^^ s3'; let ca' := (s1' &&& s2') ||| (x4' &&& s3')
  let x5' := c1' ^^^ c2'; let s5' := x5' ^^^ c3'; let d1' := (c1' &&& c2') ||| (x5' &&& c3')
  let m1 := s5' ^^^ ca'; let d2' := s5' &&& ca'
  let m23 := d1' ||| d2'
  -- cone1 内的阈值位面
  let minEq0 := cone1 ^^^ ((n0 ||| n1 ||| n23) &&& cone1)
  let minLe1 := cone1 ^^^ ((n1 ||| n23) &&& cone1)
  let minLe2 := cone1 ^^^ ((n23 ||| (n1 &&& n0)) &&& cone1)
  let minLe3 := cone1 ^^^ (n23 &&& cone1)
  let maxGe1 := (m0 ||| m1 ||| m23) &&& cone1
  let maxGe2 := (m1 ||| m23) &&& cone1
  let maxGe3 := (m23 ||| (m1 &&& m0)) &&& cone1
  let maxGe4 := m23 &&& cone1
  let has1 := minLe1 &&& maxGe1
  let has2 := minLe2 &&& maxGe2
  let has3 := minLe3 &&& maxGe3
  -- 未翻转第 1 步已知三值 want ∈ {1, 0, 2}
  let w1 := st1 &&& cone1
  let w0 := (st1 >>> 256) &&& cone1
  let wU := cone1 ^^^ (w1 ||| w0)
  -- 中心格 selfM（g₀=0 翻为 1，邻数不变）
  let sCanT := (w1 &&& has3) ||| (w0 &&& has2) ||| (wU &&& (has2 ||| has3))
  let sCanF := (w0 ||| wU) &&& (minLe1 ||| maxGe4)
  -- 8 邻格 nbrM（邻数 +1）
  let n0CanT := (w0 ||| wU) &&& has2
  let n0CanF := (w1 &&& has3) ||| (w0 &&& (minLe1 ||| maxGe4)) ||| (wU &&& (minLe1 ||| maxGe3))
  let n1CanT := (w1 &&& has2) ||| (w0 &&& has1) ||| (wU &&& (has1 ||| has2))
  let n1CanF := (w1 &&& has3) ||| (w0 &&& (minEq0 ||| maxGe4)) ||| (wU &&& (minEq0 ||| maxGe3))
  let nbrCanT := (canBe0 &&& n0CanT) ||| (canBe1 &&& n1CanT)
  let nbrCanF := (canBe0 &&& n0CanF) ||| (canBe1 &&& n1CanF)
  -- 合并 9 格的 canT / canF
  let canT := (sCanT &&& selfM) ||| (nbrCanT &&& nbrM)
  let canF := (sCanF &&& selfM) ||| (nbrCanF &&& nbrM)
  if ((canT ||| canF) &&& cone1) != cone1 then none
  else
    let outO := canT &&& (cone1 ^^^ (canF &&& cone1))
    let outZ := canF &&& (cone1 ^^^ (canT &&& cone1))
    let res := (st1 &&& fcNotConePacked ex0 1) ||| outO ||| (outZ <<< 256)
    if res == 0 then some 0 else some res

/-- 统一 3 模式角点打包层读取。 -/
def fcGetLayerPacked (mode s0 s1 s2 t : Nat) : Nat :=
  if mode == 0 then s0
  else if mode == 1 then if t % 2 == 0 then s0 else s1
  else if t == 0 then s0 else if t == 1 then s1 else s2

/-- 零元组打包三值 SWAR 迭代推进光锥到第 `t` 步。 -/
def fcBuildConePacked (mode s0 s1 s2 : Nat) (ex0 : Bool) : Nat → Option Nat
  | 0 => some s0
  | 1 => fcBuildStep1SwarPacked s0 (fcGetLayerPacked mode s0 s1 s2 1) ex0
  | t + 2 =>
    match fcBuildConePacked mode s0 s1 s2 ex0 (t + 1) with
    | none => none
    | some p =>
      let stp := swarTriStepPacked 16 256 fcFullMask fcActiveMask p
      let merged := (stp &&& fcConePacked ex0 (t + 2)) |||
                    (fcGetLayerPacked mode s0 s1 s2 (t + 2) &&& fcNotConePacked ex0 (t + 2))
      if merged == 0 then some 0 else some merged

/-- 全位并行 240-位打包三值 SWAR 角点决策树纯内核校验器。 -/
def checkCornerTreePacked (mode T : Nat) (tr : CornerTree) (s0 s1 s2 : Nat) : Bool :=
  match tr with
  | .st t wx wy =>
    if mode == 2 && !(t < 2) then false
    else if !(-7 ≤ wx && wx ≤ 6 && -7 ≤ wy && wy ≤ 5) then false
    else
      let kw := (wy + 8).toNat * 16 + (wx + 8).toNat
      let want := fcReadPacked (fcGetLayerPacked mode s0 s1 s2 (t + 1)) kw
      if want == 2 then false
      else
        let r := fcTriStepAtPacked (fcGetLayerPacked mode s0 s1 s2 t) kw
        (r == 0 || r == 1) && (r != want)
  | .hl fi wx wy =>
    if !(-7 ≤ wx && wx ≤ 6 && -7 ≤ wy && wy ≤ 5) then false
    else
      let kw := (wy + 8).toNat * 16 + (wx + 8).toNat
      let want := fcReadPacked (fcGetLayerPacked mode s0 s1 s2 T) kw
      if want == 2 then false
      else
        let ex0 : Bool := if mode == 0 then false else if mode == 1 then true else !(fi == 0)
        match fcBuildConePacked mode s0 s1 s2 ex0 T with
        | none => true
        | some p =>
          let got := fcReadPacked p kw
          (got == 0 || got == 1) && (got != want)
  | .br t idx l r =>
    idx < 65 &&
    let k := fcCornerSwarIdx idx
    if t == 0 then
      checkCornerTreePacked mode T l (s0 ||| (1 <<< (256 + k))) s1 s2 &&
      checkCornerTreePacked mode T r (s0 ||| (1 <<< k)) s1 s2
    else if t == 1 then
      checkCornerTreePacked mode T l s0 (s1 ||| (1 <<< (256 + k))) s2 &&
      checkCornerTreePacked mode T r s0 (s1 ||| (1 <<< k)) s2
    else
      checkCornerTreePacked mode T l s0 s1 (s2 ||| (1 <<< (256 + k))) &&
      checkCornerTreePacked mode T r s0 s1 (s2 ||| (1 <<< k))

/-! ### 偶中心 `D₄` 15-轨道 3-步零元组打包 SWAR 校验引擎 -/

def ed4Rep (v : Nat) : Coord :=
  match v with
  | 0 => (1, 1) | 1 => (2, 1) | 2 => (2, 2) | 3 => (3, 1) | 4 => (3, 2)
  | 5 => (3, 3) | 6 => (4, 1) | 7 => (4, 2) | 8 => (4, 3) | 9 => (4, 4)
  | 10 => (5, 1) | 11 => (5, 2) | 12 => (5, 3) | 13 => (5, 4) | _ => (5, 5)

def ed4Idx (x y : Int) : Nat :=
  let rx := if x ≥ 1 then x else 1 - x
  let ry := if y ≥ 1 then y else 1 - y
  let a := if ry ≤ rx then rx else ry
  let b := if ry ≤ rx then ry else rx
  ((a.toNat - 1) * a.toNat) / 2 + (b.toNat - 1)

def ed4OrbitSwarMask (v : Nat) : Nat :=
  (List.range 9).foldl (fun (acc : Nat) (dy : Nat) =>
    (List.range 9).foldl (fun (acc2 : Nat) (dx : Nat) =>
      let x : Int := Int.ofNat dx - 4
      let y : Int := Int.ofNat dy - 4
      if ed4Idx x y == v then
        acc2 ||| (1 <<< ((dy + 4) * 16 + (dx + 4)))
      else acc2) acc) 0

def ed4Evolve3PackedAt (st0 : Nat) (qx qy : Int) : Nat :=
  let st1 := swarTriStepPacked 16 256 fcFullMask fcActiveMask st0
  let st2 := if st1 == 0 then swarTriStepPacked 16 256 fcFullMask fcActiveMask 0
             else swarTriStepPacked 16 256 fcFullMask fcActiveMask st1
  let st3 := if st2 == 0 then swarTriStepPacked 16 256 fcFullMask fcActiveMask 0
             else swarTriStepPacked 16 256 fcFullMask fcActiveMask st2
  fcReadPacked st3 ((qy + 8).toNat * 16 + (qx + 8).toNat)

def checkED4TreePacked (tr : ED4Tree) (st : Nat) : Bool :=
  match tr with
  | .dead => ed4Evolve3PackedAt st 0 0 == 0
  | .hl ex ey qx qy =>
    -2 ≤ ex && ex ≤ 2 && -2 ≤ ey && ey ≤ 2 &&
    -1 ≤ qx && qx ≤ 1 && -1 ≤ qy && qy ≤ 1 &&
    let ke := (ey + 8).toNat * 16 + (ex + 8).toNat
    let ve := fcReadPacked st ke
    (ve != 2) &&
    let bo := 1 <<< ke
    let bz := 1 <<< (256 + ke)
    let fst :=
      if ve == 1 then (st ^^^ (st &&& bo)) ||| bz
      else (st ^^^ (st &&& bz)) ||| bo
    let v0 := ed4Evolve3PackedAt st qx qy
    let vf := if fst == 0 then ed4Evolve3PackedAt 0 qx qy else ed4Evolve3PackedAt fst qx qy
    (v0 == 0 || v0 == 1) && (vf == 0 || vf == 1) && (v0 != vf)
  | .br v l r =>
    v < 15 &&
    let m := ed4OrbitSwarMask v
    checkED4TreePacked l (st ||| (m <<< 256)) &&
    checkED4TreePacked r (st ||| m)

end IceNineLife
