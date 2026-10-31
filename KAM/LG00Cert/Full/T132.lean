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
public import KAM.LG00Cert.Full.T130
public import KAM.LG00Cert.Full.T131
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 132 (generated)

Pieces: Xv140_0 (decide), Xr140_0 (residual), Cvx140_1_0 (decide), Gx140_1_0_0 (group), Rx140_1_0
  (part), Cvx140_1_1 (decide), Gx140_1_1_0 (group), Rx140_1_1 (part), Cvx140_1_2 (decide),
  Gx140_1_2_0 (group), Rx140_1_2 (part), Cvx140_1_3 (decide), Gx140_1_3_0 (group), Cx140_1_3_0
  (chunk), Cx140_1_3_1 (chunk), Cx140_1_3_2 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullResv_140_0 :
    ((polyProductParts (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 0))) lg00CharP9.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 103 [lg00FullCh_x140_0_3_0,
      lg00FullCh_x140_0_3_1, lg00FullCh_x140_0_3_2, lg00FullCh_x140_0_3_3, lg00FullCh_x140_0_3_4,
      lg00FullCh_x140_0_3_5, lg00FullCh_x140_0_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      -4])).poly lg00CharP9 (lg00CharP9.supNormUp lg00Cert.weight) 0)) = some
      (⟨1111022927514633216⟩ : LGF) := by
  decide +kernel

theorem lg00FullRes_140_0 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      -4])).poly lg00CharP9 (lg00CharP9.supNormUp lg00Cert.weight) 0 = (⟨1111022927514633216⟩ :
      LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0, 1, 2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 103 [lg00FullCh_x140_0_3_0,
      lg00FullCh_x140_0_3_1, lg00FullCh_x140_0_3_2, lg00FullCh_x140_0_3_3, lg00FullCh_x140_0_3_4,
      lg00FullCh_x140_0_3_5, lg00FullCh_x140_0_3_6])])
    (forall_fin4 lg00FullCv_x140_0_0 lg00FullCv_x140_0_1 lg00FullCv_x140_0_2 lg00FullCv_x140_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_x140_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_x140_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_x140_0_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_x140_0_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_x140_0_0 lg00FullPrt_x140_0_1 lg00FullPrt_x140_0_2
      lg00FullPrt_x140_0_3)
    lg00FullResv_140_0

theorem lg00FullCv_x140_1_0 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 1] 0 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x140_1_0_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP9.negP)
      0 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x140_1_0 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP9.negP)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x140_1_1 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 1] 1 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x140_1_1_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP9.negP)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x140_1_1 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP9.negP)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x140_1_2 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 1] 2 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x140_1_2_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP9.negP)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_x140_1_2 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP9.negP)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_x140_1_3 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 1] 3 [[0, 1, 2]] =
      true := by
  decide +kernel

theorem lg00FullPg_x140_1_3_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP9.negP)
      3 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_x140_1_3_0 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 1]
      3 103 0 lg00FullCh_x140_1_3_0 = true := by
  decide +kernel

theorem lg00FullCk_x140_1_3_1 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 1]
      3 103 1500 lg00FullCh_x140_1_3_1 = true := by
  decide +kernel

theorem lg00FullCk_x140_1_3_2 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 1]
      3 103 3000 lg00FullCh_x140_1_3_2 = true := by
  decide +kernel

end KAM.LG00Cert
