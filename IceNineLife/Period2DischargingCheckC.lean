/-
  IceNineLife/Period2DischargingCheckC.lean
  周期-2 振荡器双放电定理纯内核 `rfl` 并行核验分片 C。
-/

import IceNineLife.Period2DischargingCert

namespace IceNineLife

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem p2Cert_chunk_2 : ((p2CanonList.drop 52).take 25).all p2CheckCanonOne = true := rfl

end IceNineLife
