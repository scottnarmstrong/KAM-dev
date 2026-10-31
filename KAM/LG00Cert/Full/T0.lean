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
# LG00 Full stage, module 0 (generated)

Pieces: S0 (segment), Cvx1_0_0 (decide), Gx1_0_0_0 (group), Rx1_0_0 (part), Cvx1_0_1 (decide),
  Gx1_0_1_0 (group), Rx1_0_1 (part), Cvx1_0_2 (decide), Gx1_0_2_0 (group), Rx1_0_2 (part), Cvx1_0_3
  (decide), Gx1_0_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegFull_0 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 0 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00FullCv_x1_0_0 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1, 0] 0 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x1_0_0_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [0, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP0.negP)
      0 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x1_0_0 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [0, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP0.negP)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x1_0_1 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1, 0] 1 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x1_0_1_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [0, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP0.negP)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x1_0_1 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [0, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP0.negP)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x1_0_2 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1, 0] 2 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x1_0_2_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [0, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP0.negP)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x1_0_2 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [0, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP0.negP)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x1_0_3 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1, 0] 3 [[0, 1, 2]] =
      true := by
  decide +kernel

theorem lg00FullPg_x1_0_3_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 0)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [0, 2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP0.negP)
      3 [0, 1, 2] = true := by
  decide +kernel

end KAM.LG00Cert
