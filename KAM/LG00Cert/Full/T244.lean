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
public import KAM.LG00Cert.Full.D4
public import KAM.LG00Cert.Full.T240
public import KAM.LG00Cert.Full.T241
public import KAM.LG00Cert.Full.T242
public import KAM.LG00Cert.Full.T243
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 244 (generated)

Pieces: Hx87_0_3 (head), Rx87_0_3 (part), Xv87_0 (decide), Xr87_0 (residual), Cvx87_1_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullHd_x87_0_3 :
    partHeadOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 10)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP10.negP)
      3 128 99 9374 (chunksLen [lg00FullCh_x87_0_3_0, lg00FullCh_x87_0_3_1, lg00FullCh_x87_0_3_2,
        lg00FullCh_x87_0_3_3, lg00FullCh_x87_0_3_4, lg00FullCh_x87_0_3_5, lg00FullCh_x87_0_3_6]) =
        true := by
  decide +kernel

theorem lg00FullPrt_x87_0_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 10)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -2])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP10.negP)
      3 = some (chunksPart lg00Cert.weight 128 99 [lg00FullCh_x87_0_3_0, lg00FullCh_x87_0_3_1,
        lg00FullCh_x87_0_3_2, lg00FullCh_x87_0_3_3, lg00FullCh_x87_0_3_4, lg00FullCh_x87_0_3_5,
        lg00FullCh_x87_0_3_6]) :=
  realPart_of_chunks lg00FullHd_x87_0_3 (ChunksOk.cons lg00FullCk_x87_0_3_0 (ChunksOk.cons
    lg00FullCk_x87_0_3_1 (ChunksOk.cons lg00FullCk_x87_0_3_2 (ChunksOk.cons lg00FullCk_x87_0_3_3
    (ChunksOk.cons lg00FullCk_x87_0_3_4 (ChunksOk.cons lg00FullCk_x87_0_3_5 (ChunksOk.cons
    lg00FullCk_x87_0_3_6 ChunksOk.nil)))))))

theorem lg00FullResv_87_0 :
    ((polyProductParts (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 10)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, -2])).poly.terms.filterMap (derivItem 0))) lg00CharP10.negP
      ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 99 [lg00FullCh_x87_0_3_0,
      lg00FullCh_x87_0_3_1, lg00FullCh_x87_0_3_2, lg00FullCh_x87_0_3_3, lg00FullCh_x87_0_3_4,
      lg00FullCh_x87_0_3_5, lg00FullCh_x87_0_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      -2])).poly lg00CharP10 (lg00CharP10.supNormUp lg00Cert.weight) 0)) = some
      (⟨1150076838898088011⟩ : LGF) := by
  decide +kernel

theorem lg00FullRes_87_0 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 10))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      -2])).poly lg00CharP10 (lg00CharP10.supNormUp lg00Cert.weight) 0 = (⟨1150076838898088011⟩ :
      LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 99 [lg00FullCh_x87_0_3_0,
      lg00FullCh_x87_0_3_1, lg00FullCh_x87_0_3_2, lg00FullCh_x87_0_3_3, lg00FullCh_x87_0_3_4,
      lg00FullCh_x87_0_3_5, lg00FullCh_x87_0_3_6])])
    (forall_fin4 lg00FullCv_x87_0_0 lg00FullCv_x87_0_1 lg00FullCv_x87_0_2 lg00FullCv_x87_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_x87_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_x87_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_x87_0_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_x87_0_3_0 (AllP.cons lg00FullPg_x87_0_3_1 (AllP.cons
      lg00FullPg_x87_0_3_2 AllP.nil)))))
    (forall_fin4 lg00FullPrt_x87_0_0 lg00FullPrt_x87_0_1 lg00FullPrt_x87_0_2 lg00FullPrt_x87_0_3)
    lg00FullResv_87_0

theorem lg00FullCv_x87_1_0 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 10)) [1, 1] 0 [[0]] = true
    := by
  decide +kernel

end KAM.LG00Cert
