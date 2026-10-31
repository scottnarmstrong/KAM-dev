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
public import KAM.LG00Cert.Low.D6
public import KAM.LG00Cert.Low.T398
public import KAM.LG00Cert.Low.T399
public import KAM.LG00Cert.Low.T400
public import KAM.LG00Cert.Low.T401
public import KAM.LG00Cert.Low.T402
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 403 (generated)

Pieces: Hx243_1_3 (head), Rx243_1_3 (part), Xv243_1 (decide), Xr243_1 (residual).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowHd_x243_1_3 :
    partHeadOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      3 128 104 112 (chunksLen [lg00LowCh_x243_1_3_0, lg00LowCh_x243_1_3_1, lg00LowCh_x243_1_3_2,
        lg00LowCh_x243_1_3_3, lg00LowCh_x243_1_3_4, lg00LowCh_x243_1_3_5, lg00LowCh_x243_1_3_6]) =
        true := by
  decide +kernel

theorem lg00LowPrt_x243_1_3 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      3 = some (chunksPart lg00Cert.weight 128 104 [lg00LowCh_x243_1_3_0, lg00LowCh_x243_1_3_1,
        lg00LowCh_x243_1_3_2, lg00LowCh_x243_1_3_3, lg00LowCh_x243_1_3_4, lg00LowCh_x243_1_3_5,
        lg00LowCh_x243_1_3_6]) :=
  realPart_of_chunks lg00LowHd_x243_1_3 (ChunksOk.cons lg00LowCk_x243_1_3_0 (ChunksOk.cons
    lg00LowCk_x243_1_3_1 (ChunksOk.cons lg00LowCk_x243_1_3_2 (ChunksOk.cons lg00LowCk_x243_1_3_3
    (ChunksOk.cons lg00LowCk_x243_1_3_4 (ChunksOk.cons lg00LowCk_x243_1_3_5 (ChunksOk.cons
    lg00LowCk_x243_1_3_6 ChunksOk.nil)))))))

theorem lg00LowResv_243_1 :
    ((polyProductParts (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1))) lg00CharP13.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 104 [lg00LowCh_x243_1_3_0,
      lg00LowCh_x243_1_3_1, lg00LowCh_x243_1_3_2, lg00LowCh_x243_1_3_3, lg00LowCh_x243_1_3_4,
      lg00LowCh_x243_1_3_5, lg00LowCh_x243_1_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      4])).poly lg00CharP13 (lg00CharP13.supNormUp lg00Cert.weight) 1)) = some
      (⟨1703745065942336873571040876⟩ : LGF) := by
  decide +kernel

theorem lg00LowRes_243_1 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 13))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      4])).poly lg00CharP13 (lg00CharP13.supNormUp lg00Cert.weight) 1 =
      (⟨1703745065942336873571040876⟩ : LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 104 [lg00LowCh_x243_1_3_0,
      lg00LowCh_x243_1_3_1, lg00LowCh_x243_1_3_2, lg00LowCh_x243_1_3_3, lg00LowCh_x243_1_3_4,
      lg00LowCh_x243_1_3_5, lg00LowCh_x243_1_3_6])])
    (forall_fin4 lg00LowCv_x243_1_0 lg00LowCv_x243_1_1 lg00LowCv_x243_1_2 lg00LowCv_x243_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_x243_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_x243_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_x243_1_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00LowPg_x243_1_3_0 (AllP.cons lg00LowPg_x243_1_3_1 (AllP.cons
      lg00LowPg_x243_1_3_2 AllP.nil)))))
    (forall_fin4 lg00LowPrt_x243_1_0 lg00LowPrt_x243_1_1 lg00LowPrt_x243_1_2 lg00LowPrt_x243_1_3)
    lg00LowResv_243_1

end KAM.LG00Cert
