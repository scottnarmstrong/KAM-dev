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
public import KAM.LG00Cert.Full.T161
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 162 (generated)

Pieces: Gx173_0_3_0 (group), Cx173_0_3_0 (chunk), Cx173_0_3_1 (chunk), Cx173_0_3_2 (chunk),
  Cx173_0_3_3 (chunk), Cx173_0_3_4 (chunk), Cx173_0_3_5 (chunk), Cx173_0_3_6 (chunk), Hx173_0_3
  (head), Rx173_0_3 (part), Xv173_0 (decide), Xr173_0 (residual), Cvx173_1_0 (decide), Gx173_1_0_0
  (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_x173_0_3_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP13.negP)
      3 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_x173_0_3_0 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      0] 3 104 0 lg00FullCh_x173_0_3_0 = true := by
  decide +kernel

theorem lg00FullCk_x173_0_3_1 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      0] 3 104 1500 lg00FullCh_x173_0_3_1 = true := by
  decide +kernel

theorem lg00FullCk_x173_0_3_2 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      0] 3 104 3000 lg00FullCh_x173_0_3_2 = true := by
  decide +kernel

theorem lg00FullCk_x173_0_3_3 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      0] 3 104 4500 lg00FullCh_x173_0_3_3 = true := by
  decide +kernel

theorem lg00FullCk_x173_0_3_4 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      0] 3 104 6000 lg00FullCh_x173_0_3_4 = true := by
  decide +kernel

theorem lg00FullCk_x173_0_3_5 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      0] 3 104 7500 lg00FullCh_x173_0_3_5 = true := by
  decide +kernel

theorem lg00FullCk_x173_0_3_6 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      0] 3 104 9000 lg00FullCh_x173_0_3_6 = true := by
  decide +kernel

theorem lg00FullHd_x173_0_3 :
    partHeadOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP13.negP)
      3 128 104 112 (chunksLen [lg00FullCh_x173_0_3_0, lg00FullCh_x173_0_3_1,
        lg00FullCh_x173_0_3_2, lg00FullCh_x173_0_3_3, lg00FullCh_x173_0_3_4, lg00FullCh_x173_0_3_5,
        lg00FullCh_x173_0_3_6]) = true := by
  decide +kernel

theorem lg00FullPrt_x173_0_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP13.negP)
      3 = some (chunksPart lg00Cert.weight 128 104 [lg00FullCh_x173_0_3_0, lg00FullCh_x173_0_3_1,
        lg00FullCh_x173_0_3_2, lg00FullCh_x173_0_3_3, lg00FullCh_x173_0_3_4, lg00FullCh_x173_0_3_5,
        lg00FullCh_x173_0_3_6]) :=
  realPart_of_chunks lg00FullHd_x173_0_3 (ChunksOk.cons lg00FullCk_x173_0_3_0 (ChunksOk.cons
    lg00FullCk_x173_0_3_1 (ChunksOk.cons lg00FullCk_x173_0_3_2 (ChunksOk.cons lg00FullCk_x173_0_3_3
    (ChunksOk.cons lg00FullCk_x173_0_3_4 (ChunksOk.cons lg00FullCk_x173_0_3_5 (ChunksOk.cons
    lg00FullCk_x173_0_3_6 ChunksOk.nil)))))))

theorem lg00FullResv_173_0 :
    ((polyProductParts (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 0))) lg00CharP13.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 104 [lg00FullCh_x173_0_3_0,
      lg00FullCh_x173_0_3_1, lg00FullCh_x173_0_3_2, lg00FullCh_x173_0_3_3, lg00FullCh_x173_0_3_4,
      lg00FullCh_x173_0_3_5, lg00FullCh_x173_0_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      4])).poly lg00CharP13 (lg00CharP13.supNormUp lg00Cert.weight) 0)) = some
      (⟨1309837478119947386⟩ : LGF) := by
  decide +kernel

theorem lg00FullRes_173_0 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      4])).poly lg00CharP13 (lg00CharP13.supNormUp lg00Cert.weight) 0 = (⟨1309837478119947386⟩ :
      LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0, 1, 2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 104 [lg00FullCh_x173_0_3_0,
      lg00FullCh_x173_0_3_1, lg00FullCh_x173_0_3_2, lg00FullCh_x173_0_3_3, lg00FullCh_x173_0_3_4,
      lg00FullCh_x173_0_3_5, lg00FullCh_x173_0_3_6])])
    (forall_fin4 lg00FullCv_x173_0_0 lg00FullCv_x173_0_1 lg00FullCv_x173_0_2 lg00FullCv_x173_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_x173_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_x173_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_x173_0_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_x173_0_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_x173_0_0 lg00FullPrt_x173_0_1 lg00FullPrt_x173_0_2
      lg00FullPrt_x173_0_3)
    lg00FullResv_173_0

theorem lg00FullCv_x173_1_0 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1] 0 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x173_1_0_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
