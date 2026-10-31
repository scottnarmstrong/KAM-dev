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
public import KAM.LG00Cert.Low.D8
public import KAM.LG00Cert.Low.T510
public import KAM.LG00Cert.Low.T511
public import KAM.LG00Cert.Low.T512
public import KAM.LG00Cert.Low.T513
public import KAM.LG00Cert.Low.T514
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 515 (generated)

Pieces: Xv294_1 (decide), Xr294_1 (residual).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowResv_294_1 :
    ((polyProductParts (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 19)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [4, 0])).poly.terms.filterMap (derivItem 1))) lg00CharP19.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 92 [lg00LowCh_x294_1_3_0,
      lg00LowCh_x294_1_3_1, lg00LowCh_x294_1_3_2, lg00LowCh_x294_1_3_3, lg00LowCh_x294_1_3_4,
      lg00LowCh_x294_1_3_5])]).map (expResidualOf lg00Cert.weight (charPhaseModel 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [4, 0])).poly lg00CharP19
      (lg00CharP19.supNormUp lg00Cert.weight) 1)) = some (⟨1879540998259500837978236130⟩ : LGF)
    := by
  decide +kernel

theorem lg00LowRes_294_1 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 19))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [4,
      0])).poly lg00CharP19 (lg00CharP19.supNormUp lg00Cert.weight) 1 =
      (⟨1879540998259500837978236130⟩ : LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 92 [lg00LowCh_x294_1_3_0,
      lg00LowCh_x294_1_3_1, lg00LowCh_x294_1_3_2, lg00LowCh_x294_1_3_3, lg00LowCh_x294_1_3_4,
      lg00LowCh_x294_1_3_5])])
    (forall_fin4 lg00LowCv_x294_1_0 lg00LowCv_x294_1_1 lg00LowCv_x294_1_2 lg00LowCv_x294_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_x294_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_x294_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_x294_1_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00LowPg_x294_1_3_0 (AllP.cons lg00LowPg_x294_1_3_1 (AllP.cons
      lg00LowPg_x294_1_3_2 AllP.nil)))))
    (forall_fin4 lg00LowPrt_x294_1_0 lg00LowPrt_x294_1_1 lg00LowPrt_x294_1_2 lg00LowPrt_x294_1_3)
    lg00LowResv_294_1

end KAM.LG00Cert
