/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.FormatK
public import KAM.LG00Cert.FormatQ
public import KAM.LG00Cert.Kernel.DecodeChunks
public import KAM.LG00Cert.Kernel.Ranges
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import KAM.LG00Cert.Low.Ckpt
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1400 (generated)

Pieces: Rx876_0_2 (part), Cvx876_0_3 (decide), Gx876_0_3_0 (group), Gx876_0_3_1 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_x876_0_2 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 14)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, -3])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP14.negP)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_x876_0_3 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 14)) [1, 0] 3 [[0], [1],
      [2]] = true := by
  decide +kernel

theorem lg00LowPg_x876_0_3_0 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 14)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, -3])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP14.negP)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPg_x876_0_3_1 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 14)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, -3])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP14.negP)
      3 [1] = true := by
  decide +kernel

end KAM.LG00Cert
