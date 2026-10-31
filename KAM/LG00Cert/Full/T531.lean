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
public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 531 (generated)

Pieces: Gx329_1_0_0 (group), Rx329_1_0 (part), Cvx329_1_1 (decide), Gx329_1_1_0 (group), Rx329_1_1
  (part), Cvx329_1_2 (decide), Gx329_1_2_0 (group), Rx329_1_2 (part), Cvx329_1_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_x329_1_0_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 5)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP5.negP)
      0 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x329_1_0 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 5)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP5.negP)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x329_1_1 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 5)) [1, 1] 1 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x329_1_1_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 5)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP5.negP)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x329_1_1 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 5)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP5.negP)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x329_1_2 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 5)) [1, 1] 2 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x329_1_2_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 5)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP5.negP)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x329_1_2 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 5)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, -1])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP5.negP)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x329_1_3 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 5)) [1, 1] 3 [[0], [1],
      [2]] = true := by
  decide +kernel

end KAM.LG00Cert
