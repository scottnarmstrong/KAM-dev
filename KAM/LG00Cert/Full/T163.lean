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
public import KAM.LG00Cert.Full.D7
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 163 (generated)

Pieces: Rx173_1_0 (part), Cvx173_1_1 (decide), Gx173_1_1_0 (group), Rx173_1_1 (part), Cvx173_1_2
  (decide), Gx173_1_2_0 (group), Rx173_1_2 (part), Cvx173_1_3 (decide), Gx173_1_3_0 (group),
  Cx173_1_3_0 (chunk), Cx173_1_3_1 (chunk), Cx173_1_3_2 (chunk), Cx173_1_3_3 (chunk), Cx173_1_3_4
  (chunk), Cx173_1_3_5 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_x173_1_0 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x173_1_1 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1] 1 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x173_1_1_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x173_1_1 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x173_1_2 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1] 2 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x173_1_2_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x173_1_2 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x173_1_3 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1] 3 [[0, 1, 2]]
      = true := by
  decide +kernel

theorem lg00FullPg_x173_1_3_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      3 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_x173_1_3_0 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      1] 3 104 0 lg00FullCh_x173_1_3_0 = true := by
  decide +kernel

theorem lg00FullCk_x173_1_3_1 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      1] 3 104 1500 lg00FullCh_x173_1_3_1 = true := by
  decide +kernel

theorem lg00FullCk_x173_1_3_2 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      1] 3 104 3000 lg00FullCh_x173_1_3_2 = true := by
  decide +kernel

theorem lg00FullCk_x173_1_3_3 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      1] 3 104 4500 lg00FullCh_x173_1_3_3 = true := by
  decide +kernel

theorem lg00FullCk_x173_1_3_4 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      1] 3 104 6000 lg00FullCh_x173_1_3_4 = true := by
  decide +kernel

theorem lg00FullCk_x173_1_3_5 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      1] 3 104 7500 lg00FullCh_x173_1_3_5 = true := by
  decide +kernel

end KAM.LG00Cert
