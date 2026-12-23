/-
  IceNineLife/TwoStepSelfHealingEngine.lean

  `TwoStepSelfHealing` 26 棵 `D₄` 规范型决策树的纯计算检验引擎定义（独立提取以支持并行模块校验）。
-/

import IceNineLife.SelfHealingObstructions
import IceNineLife.TwoStepSelfHealingCert

namespace IceNineLife

def t2BitK (n i : Nat) : Bool :=
  Nat.testBit n i

def t2D4Idx5 (s : D4) (i : Nat) : Nat :=
  let x := i % 5; let y := i / 5
  match s with
  | .id => y * 5 + x
  | .rot90 => x * 5 + (4 - y)
  | .rot180 => (4 - y) * 5 + (4 - x)
  | .rot270 => (4 - x) * 5 + y
  | .flipX => y * 5 + (4 - x)
  | .flipY => (4 - y) * 5 + x
  | .flipDiag => x * 5 + y
  | .flipAntiDiag => (4 - x) * 5 + (4 - y)

def t2D4Idx3 (s : D4) (p : Nat) : Nat :=
  let x := p % 3; let y := p / 3
  match s with
  | .id => y * 3 + x
  | .rot90 => x * 3 + (2 - y)
  | .rot180 => (2 - y) * 3 + (2 - x)
  | .rot270 => (2 - x) * 3 + y
  | .flipX => y * 3 + (2 - x)
  | .flipY => (2 - y) * 3 + x
  | .flipDiag => x * 3 + y
  | .flipAntiDiag => (2 - x) * 3 + (2 - y)

def t2D4Mask3 (s : D4) (m : Nat) : Nat :=
  (List.range 9).foldl (fun acc p =>
    if t2BitK m p then acc + 2 ^ t2D4Idx3 s p else acc) 0

def t2TriVal (ones zeros i : Nat) : Nat :=
  if t2BitK ones i then 1 else if t2BitK zeros i then 0 else 2

def t2TriBounds (f : Nat → Nat) : List Nat → Nat × Nat
  | [] => (0, 0)
  | i :: is =>
    let (mn, mx) := t2TriBounds f is
    let v := f i
    if v == 1 then (mn + 1, mx + 1)
    else if v == 0 then (mn, mx)
    else (mn, mx + 1)

def t2TriRuleFast (c minN maxN : Nat) : Nat :=
  let canT :=
    (c != 0 && (Nat.ble minN 2 && Nat.ble 2 maxN || Nat.ble minN 3 && Nat.ble 3 maxN)) ||
    (c != 1 && (Nat.ble minN 3 && Nat.ble 3 maxN))
  let canF :=
    (c != 0 && (Nat.ble minN 1 || Nat.ble 4 maxN)) ||
    (c != 1 && (Nat.ble minN 2 || Nat.ble 4 maxN))
  if canT && !canF then 1 else if !canT && canF then 0 else 2

def t2NbrIdx5 (cx cy : Nat) : List Nat :=
  [(cy - 1) * 5 + (cx - 1), cy * 5 + (cx - 1), (cy + 1) * 5 + (cx - 1),
   (cy - 1) * 5 + cx,                          (cy + 1) * 5 + cx,
   (cy - 1) * 5 + (cx + 1), cy * 5 + (cx + 1), (cy + 1) * 5 + (cx + 1)]

def t2CheckG1Refute (ones zeros P p : Nat) : Bool :=
  if p ≥ 9 then false
  else
    let cx := p % 3 + 1
    let cy := p / 3 + 1
    let c := t2TriVal ones zeros (cy * 5 + cx)
    let (mn, mx) := t2TriBounds (t2TriVal ones zeros) (t2NbrIdx5 cx cy)
    let r := t2TriRuleFast c mn mx
    r != 2 && ((r == 1) != t2BitK P p)

def t2FlippedSelfFast (mn mx : Nat) (origE want : Bool) : Nat :=
  if !(Nat.ble mn mx) then 3
  else
    let has := fun k => Nat.ble mn k && Nat.ble k mx
    let hasOut := Nat.ble mn 1 || Nat.ble 4 mx
    if !origE then
      if want then if has 3 then 1 else 3
      else
        let cT := has 2
        if cT && hasOut then 2 else if cT then 1 else if hasOut then 0 else 3
    else
      if want then
        let cT := has 3
        let cF := has 2
        if cT && cF then 2 else if cT then 1 else if cF then 0 else 3
      else
        if hasOut then 0 else 3

def t2FlippedNbrOne (cv : Bool) (mn7 mx7 : Nat) (origE want : Bool) : Bool × Bool :=
  let has := fun k => Nat.ble mn7 k && Nat.ble k mx7
  if !origE then
    if !cv then
      if want then (false, has 3) else (has 2, Nat.ble mn7 1 || Nat.ble 4 mx7)
    else
      if want then (has 2, has 3) else (has 1, mn7 == 0 || Nat.ble 4 mx7)
  else
    if !cv then
      if want then (false, has 2) else (has 3, Nat.ble mn7 1 || Nat.ble 4 mx7)
    else
      if want then (has 2, has 1) else (has 3, mn7 == 0 || Nat.ble 4 mx7)

def t2FlippedNbrFast (c mn7 mx7 : Nat) (origE want : Bool) : Nat :=
  if !(Nat.ble mn7 mx7) then 3
  else
    let p0 := if c != 1 then t2FlippedNbrOne false mn7 mx7 origE want else (false, false)
    let p1 := if c != 0 then t2FlippedNbrOne true mn7 mx7 origE want else (false, false)
    let cT := p0.1 || p1.1
    let cF := p0.2 || p1.2
    if cT && cF then 2 else if cT then 1 else if cF then 0 else 3

def t2FlippedCellTri (ones zeros cx cy : Nat) (want : Bool) (ex ey : Nat) (origE : Bool) : Nat :=
  let dx := if ex ≥ cx then ex - cx else cx - ex
  let dy := if ey ≥ cy then ey - cy else cy - ey
  if dx > 1 || dy > 1 then
    if want then 1 else 0
  else if cx == ex && cy == ey then
    let (mn, mx) := t2TriBounds (t2TriVal ones zeros) (t2NbrIdx5 cx cy)
    t2FlippedSelfFast mn mx origE want
  else
    let eIdx := ey * 5 + ex
    let (mn7, mx7) := t2TriBounds (t2TriVal ones zeros) ((t2NbrIdx5 cx cy).filter (fun i => i != eIdx))
    let c := t2TriVal ones zeros (cy * 5 + cx)
    t2FlippedNbrFast c mn7 mx7 origE want

def t2TriBoundsOr3 (f : Nat → Nat) : List Nat → Option (Nat × Nat)
  | [] => some (0, 0)
  | i :: is =>
    match t2TriBoundsOr3 f is with
    | none => none
    | some (mn, mx) =>
      let v := f i
      if v == 3 then none
      else if v == 1 then some (mn + 1, mx + 1)
      else if v == 0 then some (mn, mx)
      else some (mn, mx + 1)

def t2CheckFlipOneOrig (ones zeros P ex ey : Nat) (origE : Bool) : Bool :=
  let v := fun p => t2FlippedCellTri ones zeros (p % 3 + 1) (p / 3 + 1) (t2BitK P p) ex ey origE
  let v4 := v 4
  if v4 == 3 then true
  else match t2TriBoundsOr3 v [0, 1, 2, 3, 5, 6, 7, 8] with
    | none => true
    | some (mn, mx) => t2TriRuleFast v4 mn mx == 0

def t2CheckFlipRefute (ones zeros P e : Nat) : Bool :=
  if e ≥ 25 then false
  else
    let ex := e % 5
    let ey := e / 5
    let orig := t2TriVal ones zeros e
    let ok0 := if orig == 1 then true else t2CheckFlipOneOrig ones zeros P ex ey false
    let ok1 := if orig == 0 then true else t2CheckFlipOneOrig ones zeros P ex ey true
    ok0 && ok1

/-- 7 个步骤 1 幸存的 `5×5` 精确掩码。 -/
def t2SurvMasks : List Nat :=
  [6323225, 7371801, 10549272, 11566105, 22051850, 26246155, 26277895]

def t2IsSymInv5 (s : D4) (ones zeros : Nat) : Bool :=
  (List.range 25).all fun i =>
    let j := t2D4Idx5 s i
    (t2BitK ones i == t2BitK ones j) && (t2BitK zeros i == t2BitK zeros j)

def checkT2Tree (P : Nat) (t : T2Tree) (ones zeros : Nat) : Bool :=
  match t with
  | .g1 p => t2CheckG1Refute ones zeros P p
  | .fl e => t2CheckFlipRefute ones zeros P e
  | .sv m => (ones == m) && ((ones + zeros) == 33554431) && t2SurvMasks.contains m
  | .br v l r =>
    v < 25 && !t2BitK ones v && !t2BitK zeros v &&
    checkT2Tree P l ones (zeros + 2 ^ v) &&
    checkT2Tree P r (ones + 2 ^ v) zeros
  | .sym v w s l rr =>
    v < 25 && w < 25 && v != w && (s.inv == s) &&
    (t2D4Idx5 s v == w) && (t2D4Mask3 s P == P) &&
    !t2BitK ones v && !t2BitK zeros v && !t2BitK ones w && !t2BitK zeros w &&
    t2IsSymInv5 s ones zeros &&
    checkT2Tree P l ones (zeros + 2 ^ v) &&
    checkT2Tree P rr (ones + 2 ^ v + 2 ^ w) zeros

end IceNineLife
