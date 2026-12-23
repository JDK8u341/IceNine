/-
  IceNineLife/Period2DischargingCheckB.lean
  周期-2 振荡器双放电定理纯内核 `rfl` 并行核验分片 B。
-/

import IceNineLife.Period2DischargingCert

namespace IceNineLife

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem p2Cert_chunk_1 : ((p2CanonList.drop 26).take 26).all p2CheckCanonOne = true := rfl

end IceNineLife
