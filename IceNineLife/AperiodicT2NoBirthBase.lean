/-
  IceNineLife/AperiodicT2NoBirthBase.lean

  非周期 `T = 2` 零出生自愈不可能性 10 轨道 `D₄` 证书分片的共享归一化映射（零对称性、零周期性）。
-/

import IceNineLife.PureKernelLRAT16

namespace IceNineLife

def apT2NoBirthFlipCoordU (fid : Nat) : Nat × Nat :=
  match fid with
  | 1 => (14, 14)
  | 2 => (15, 14)
  | 3 => (16, 14)
  | 4 => (17, 14)
  | 5 => (18, 14)
  | 6 => (14, 15)
  | 7 => (15, 15)
  | 8 => (16, 15)
  | 9 => (17, 15)
  | 10 => (18, 15)
  | 11 => (14, 16)
  | 12 => (15, 16)
  | 13 => (16, 16)
  | 14 => (17, 16)
  | 15 => (18, 16)
  | 16 => (14, 17)
  | 17 => (15, 17)
  | 18 => (16, 17)
  | 19 => (17, 17)
  | 20 => (18, 17)
  | 21 => (14, 18)
  | 22 => (15, 18)
  | 23 => (16, 18)
  | 24 => (17, 18)
  | 25 => (18, 18)
  | _ => (16, 16)

def apT2NoBirthNormU (fid t ux uy : Nat) : Nat × Bool :=
  match fid with
  | 0 => (packKeyU 0 t ux uy, false)
  | k + 1 =>
    let (fx, fy) := apT2NoBirthFlipCoordU (k + 1)
    match t with
    | 0 => (packKeyU 0 0 ux uy, Nat.beq ux fx && Nat.beq uy fy)
    | _ =>
      match Nat.beq t 2 && Nat.beq ux 16 && Nat.beq uy 16 with
      | true => (packKeyU 0 2 16 16, false)
      | false =>
        match Nat.ble ux (fx + t) && Nat.ble fx (ux + t) && Nat.ble uy (fy + t) && Nat.ble fy (uy + t) with
        | true => (packKeyU (k + 1) t ux uy, false)
        | false => (packKeyU 0 t ux uy, false)

end IceNineLife
