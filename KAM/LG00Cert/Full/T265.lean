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
public import KAM.LG00Cert.Full.D5
public import KAM.LG00Cert.Full.T261
public import KAM.LG00Cert.Full.T262
public import KAM.LG00Cert.Full.T263
public import KAM.LG00Cert.Full.T264
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 265 (generated)

Pieces: Xv102_0 (decide), Xr102_0 (residual), Cvx102_1_0 (decide), Gx102_1_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullResv_102_0 :
    ((polyProductParts (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 12)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, 2])).poly.terms.filterMap (derivItem 0))) lg00CharP12.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 100 [lg00FullCh_x102_0_3_0,
      lg00FullCh_x102_0_3_1, lg00FullCh_x102_0_3_2, lg00FullCh_x102_0_3_3, lg00FullCh_x102_0_3_4,
      lg00FullCh_x102_0_3_5, lg00FullCh_x102_0_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      2])).poly lg00CharP12 (lg00CharP12.supNormUp lg00Cert.weight) 0)) = some
      (⟨1108552365105089619⟩ : LGF) := by
  decide +kernel

theorem lg00FullRes_102_0 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 12))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      2])).poly lg00CharP12 (lg00CharP12.supNormUp lg00Cert.weight) 0 = (⟨1108552365105089619⟩ :
      LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 100 [lg00FullCh_x102_0_3_0,
      lg00FullCh_x102_0_3_1, lg00FullCh_x102_0_3_2, lg00FullCh_x102_0_3_3, lg00FullCh_x102_0_3_4,
      lg00FullCh_x102_0_3_5, lg00FullCh_x102_0_3_6])])
    (forall_fin4 lg00FullCv_x102_0_0 lg00FullCv_x102_0_1 lg00FullCv_x102_0_2 lg00FullCv_x102_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_x102_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_x102_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_x102_0_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_x102_0_3_0 (AllP.cons lg00FullPg_x102_0_3_1 (AllP.cons
      lg00FullPg_x102_0_3_2 AllP.nil)))))
    (forall_fin4 lg00FullPrt_x102_0_0 lg00FullPrt_x102_0_1 lg00FullPrt_x102_0_2
      lg00FullPrt_x102_0_3)
    lg00FullResv_102_0

theorem lg00FullCv_x102_1_0 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 12)) [1, 1] 0 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x102_1_0_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 12)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 2])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP12.negP)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
