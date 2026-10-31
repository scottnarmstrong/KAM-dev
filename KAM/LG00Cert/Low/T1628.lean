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
public import KAM.LG00Cert.Low.D23
public import KAM.LG00Cert.Low.T1624
public import KAM.LG00Cert.Low.T1625
public import KAM.LG00Cert.Low.T1626
public import KAM.LG00Cert.Low.T1627
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1628 (generated)

Pieces: Hx1042_0_3 (head), Rx1042_0_3 (part), Xv1042_0 (decide), Xr1042_0 (residual), Cvx1042_1_0
  (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowHd_x1042_0_3 :
    partHeadOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [5, -1])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP21.negP)
      3 128 97 9180 (chunksLen [lg00LowCh_x1042_0_3_0, lg00LowCh_x1042_0_3_1,
        lg00LowCh_x1042_0_3_2, lg00LowCh_x1042_0_3_3, lg00LowCh_x1042_0_3_4, lg00LowCh_x1042_0_3_5,
        lg00LowCh_x1042_0_3_6]) = true := by
  decide +kernel

theorem lg00LowPrt_x1042_0_3 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1,
      0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [5, -1])).poly.terms.filterMap (derivItem 0)))
      (lg00CharP21.negP)
      3 = some (chunksPart lg00Cert.weight 128 97 [lg00LowCh_x1042_0_3_0, lg00LowCh_x1042_0_3_1,
        lg00LowCh_x1042_0_3_2, lg00LowCh_x1042_0_3_3, lg00LowCh_x1042_0_3_4, lg00LowCh_x1042_0_3_5,
        lg00LowCh_x1042_0_3_6]) :=
  realPart_of_chunks lg00LowHd_x1042_0_3 (ChunksOk.cons lg00LowCk_x1042_0_3_0 (ChunksOk.cons
    lg00LowCk_x1042_0_3_1 (ChunksOk.cons lg00LowCk_x1042_0_3_2 (ChunksOk.cons lg00LowCk_x1042_0_3_3
    (ChunksOk.cons lg00LowCk_x1042_0_3_4 (ChunksOk.cons lg00LowCk_x1042_0_3_5 (ChunksOk.cons
    lg00LowCk_x1042_0_3_6 ChunksOk.nil)))))))

theorem lg00LowResv_1042_0 :
    ((polyProductParts (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [5, -1])).poly.terms.filterMap (derivItem 0))) lg00CharP21.negP
      ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 97 [lg00LowCh_x1042_0_3_0,
      lg00LowCh_x1042_0_3_1, lg00LowCh_x1042_0_3_2, lg00LowCh_x1042_0_3_3, lg00LowCh_x1042_0_3_4,
      lg00LowCh_x1042_0_3_5, lg00LowCh_x1042_0_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [5,
      -1])).poly lg00CharP21 (lg00CharP21.supNormUp lg00Cert.weight) 0)) = some
      (⟨2065265409713859052633689135⟩ : LGF) := by
  decide +kernel

theorem lg00LowRes_1042_0 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [5,
      -1])).poly lg00CharP21 (lg00CharP21.supNormUp lg00Cert.weight) 0 =
      (⟨2065265409713859052633689135⟩ : LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 97 [lg00LowCh_x1042_0_3_0,
      lg00LowCh_x1042_0_3_1, lg00LowCh_x1042_0_3_2, lg00LowCh_x1042_0_3_3, lg00LowCh_x1042_0_3_4,
      lg00LowCh_x1042_0_3_5, lg00LowCh_x1042_0_3_6])])
    (forall_fin4 lg00LowCv_x1042_0_0 lg00LowCv_x1042_0_1 lg00LowCv_x1042_0_2 lg00LowCv_x1042_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_x1042_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_x1042_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_x1042_0_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00LowPg_x1042_0_3_0 (AllP.cons lg00LowPg_x1042_0_3_1 (AllP.cons
      lg00LowPg_x1042_0_3_2 AllP.nil)))))
    (forall_fin4 lg00LowPrt_x1042_0_0 lg00LowPrt_x1042_0_1 lg00LowPrt_x1042_0_2
      lg00LowPrt_x1042_0_3)
    lg00LowResv_1042_0

theorem lg00LowCv_x1042_1_0 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 21)) [1, 1] 0 [[0]] = true
    := by
  decide +kernel

end KAM.LG00Cert
