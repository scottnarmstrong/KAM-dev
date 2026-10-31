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
# LG00 Low stage, module 1629 (generated)

Pieces: Gx1042_1_0_0 (group), Rx1042_1_0 (part), Cvx1042_1_1 (decide), Gx1042_1_1_0 (group),
  Rx1042_1_1 (part), Cvx1042_1_2 (decide), Gx1042_1_2_0 (group), Rx1042_1_2 (part), Cvx1042_1_3
  (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_x1042_1_0_0 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [5, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP21.negP)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPrt_x1042_1_0 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [5, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP21.negP)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_x1042_1_1 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1, 1] 1 [[0]] = true
    := by
  decide +kernel

theorem lg00LowPg_x1042_1_1_0 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [5, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP21.negP)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_x1042_1_1 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [5, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP21.negP)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_x1042_1_2 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1, 1] 2 [[0]] = true
    := by
  decide +kernel

theorem lg00LowPg_x1042_1_2_0 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [5, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP21.negP)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_x1042_1_2 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [5, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP21.negP)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_x1042_1_3 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1, 1] 3 [[0], [1],
      [2]] = true := by
  decide +kernel

end KAM.LG00Cert
