/-
  IceNineLife/Period2DischargingCheckD.lean
  周期-2 振荡器双放电定理纯内核 `rfl` 并行核验分片 D。
-/

import IceNineLife.Period2DischargingCert

namespace IceNineLife

set_option maxRecDepth 4096

theorem p2Cert_chunk_3 : (p2CanonList.drop 77).all p2CheckCanonOne = true := rfl

end IceNineLife
