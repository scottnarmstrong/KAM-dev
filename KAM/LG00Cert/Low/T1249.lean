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
public import KAM.LG00Cert.Low.D18
public import KAM.LG00Cert.Low.T1245
public import KAM.LG00Cert.Low.T1246
public import KAM.LG00Cert.Low.T1247
public import KAM.LG00Cert.Low.T1248
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1249 (generated)

Pieces: Hx757_0_3 (head), Rx757_0_3 (part), Xv757_0 (decide), Xr757_0 (residual), Cvx757_1_0
  (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowHd_x757_0_3 :
    partHeadOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 15)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, -1])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP15.negP)
      3 128 97 9180 (chunksLen [lg00LowCh_x757_0_3_0, lg00LowCh_x757_0_3_1, lg00LowCh_x757_0_3_2,
        lg00LowCh_x757_0_3_3, lg00LowCh_x757_0_3_4, lg00LowCh_x757_0_3_5, lg00LowCh_x757_0_3_6]) =
        true := by
  decide +kernel

theorem lg00LowPrt_x757_0_3 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 15)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, -1])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP15.negP)
      3 = some (chunksPart lg00Cert.weight 128 97 [lg00LowCh_x757_0_3_0, lg00LowCh_x757_0_3_1,
        lg00LowCh_x757_0_3_2, lg00LowCh_x757_0_3_3, lg00LowCh_x757_0_3_4, lg00LowCh_x757_0_3_5,
        lg00LowCh_x757_0_3_6]) :=
  realPart_of_chunks lg00LowHd_x757_0_3 (ChunksOk.cons lg00LowCk_x757_0_3_0 (ChunksOk.cons
    lg00LowCk_x757_0_3_1 (ChunksOk.cons lg00LowCk_x757_0_3_2 (ChunksOk.cons lg00LowCk_x757_0_3_3
    (ChunksOk.cons lg00LowCk_x757_0_3_4 (ChunksOk.cons lg00LowCk_x757_0_3_5 (ChunksOk.cons
    lg00LowCk_x757_0_3_6 ChunksOk.nil)))))))

theorem lg00LowResv_757_0 :
    ((polyProductParts (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 15)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [3, -1])).poly.terms.filterMap (derivItem 0))) lg00CharP15.negP
      ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 97 [lg00LowCh_x757_0_3_0,
      lg00LowCh_x757_0_3_1, lg00LowCh_x757_0_3_2, lg00LowCh_x757_0_3_3, lg00LowCh_x757_0_3_4,
      lg00LowCh_x757_0_3_5, lg00LowCh_x757_0_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [3,
      -1])).poly lg00CharP15 (lg00CharP15.supNormUp lg00Cert.weight) 0)) = some
      (⟨1759544844138240690646283412⟩ : LGF) := by
  decide +kernel

theorem lg00LowRes_757_0 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 15))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [3,
      -1])).poly lg00CharP15 (lg00CharP15.supNormUp lg00Cert.weight) 0 =
      (⟨1759544844138240690646283412⟩ : LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 97 [lg00LowCh_x757_0_3_0,
      lg00LowCh_x757_0_3_1, lg00LowCh_x757_0_3_2, lg00LowCh_x757_0_3_3, lg00LowCh_x757_0_3_4,
      lg00LowCh_x757_0_3_5, lg00LowCh_x757_0_3_6])])
    (forall_fin4 lg00LowCv_x757_0_0 lg00LowCv_x757_0_1 lg00LowCv_x757_0_2 lg00LowCv_x757_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_x757_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_x757_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_x757_0_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00LowPg_x757_0_3_0 (AllP.cons lg00LowPg_x757_0_3_1 (AllP.cons
      lg00LowPg_x757_0_3_2 AllP.nil)))))
    (forall_fin4 lg00LowPrt_x757_0_0 lg00LowPrt_x757_0_1 lg00LowPrt_x757_0_2 lg00LowPrt_x757_0_3)
    lg00LowResv_757_0

theorem lg00LowCv_x757_1_0 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 15)) [1, 1] 0 [[0]] = true
    := by
  decide +kernel

end KAM.LG00Cert
