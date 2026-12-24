/-
  IceNineLife.lean

  标准康威生命游戏（B3/S23）中 IceNine、多晶晶界缺陷、对抗性黑洞模式与超稳定构型阻碍、
  永久死核/可重燃逻辑分离、高密度方块阵列与四轴窄带湮灭、1–2 步/对称/有限角点自修复分类、
  静物与周期 2 放电紧致上界、空洞聚类与低密度小聚类精确分类、半平面可控性与关联抽象域侵蚀障碍、
  随机汤遍历理论与纯内核 16 叉树 LRAT 验证引擎、以及全平面飞船-灰烬碰撞精确亚临界分支比分类的
  Lean 4 形式化证明库根模块入口（共 39 个主模块 / 71 个库文件，纯核心库零外部依赖）。
-/

import IceNineLife.GameOfLife
import IceNineLife.Symmetry
import IceNineLife.Tiling
import IceNineLife.IceNine
import IceNineLife.BlackHoleSuperstable
import IceNineLife.Density
import IceNineLife.DefectIceNine
import IceNineLife.Polycrystalline
import IceNineLife.BlackHoleObstructions
import IceNineLife.DeadCoreAndObliteration
import IceNineLife.Height2Annihilation
import IceNineLife.Diag2Annihilation
import IceNineLife.SharpObstructions
import IceNineLife.FiniteSupportCaps
import IceNineLife.SelfHealingObstructions
import IceNineLife.Pitch4LatticeAnnihilation
import IceNineLife.RandomSoupErgodic
import IceNineLife.Pitch3FiniteAnnihilation
import IceNineLife.SparseAshAndClusters
import IceNineLife.Pitch3UniversalAnnihilation
import IceNineLife.TwoStepSelfHealing
import IceNineLife.StillLifeDischarging
import IceNineLife.SwarBitboard
import IceNineLife.SwarTriBitboard
import IceNineLife.FiniteCornerAndStripeHealing
import IceNineLife.HoleClusterRigidity
import IceNineLife.Diag3UniversalAnnihilation
import IceNineLife.Period2Discharging
import IceNineLife.PolycrystallineDefectEnergy
import IceNineLife.PureKernelLRAT
import IceNineLife.PureKernelLRAT16
import IceNineLife.PureKernelLRAT16Bounded
import IceNineLife.AperiodicT2NoBirth
import IceNineLife.Period2LRATHealing
import IceNineLife.SmallPClusterExpansion
import IceNineLife.HalfPlaneControlAndErosion
import IceNineLife.GliderBlockZeroOutput
import IceNineLife.LwssBlockZeroOutput
import IceNineLife.GliderBlinkerExactRatio
