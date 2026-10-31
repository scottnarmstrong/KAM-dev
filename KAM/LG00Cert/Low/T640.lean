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
public import KAM.LG00Cert.Low.D10
public import KAM.LG00Cert.Low.D9
public import KAM.LG00Cert.Low.T635
public import KAM.LG00Cert.Low.T636
public import KAM.LG00Cert.Low.T637
public import KAM.LG00Cert.Low.T638
public import KAM.LG00Cert.Low.T639
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 640 (generated)

Pieces: Xv388_1 (decide), Xr388_1 (residual).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowResv_388_1 :
    ((polyProductParts (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 20)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [4, 2])).poly.terms.filterMap (derivItem 1))) lg00CharP20.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 100 [lg00LowCh_x388_1_3_0,
      lg00LowCh_x388_1_3_1, lg00LowCh_x388_1_3_2, lg00LowCh_x388_1_3_3, lg00LowCh_x388_1_3_4,
      lg00LowCh_x388_1_3_5, lg00LowCh_x388_1_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [4,
      2])).poly lg00CharP20 (lg00CharP20.supNormUp lg00Cert.weight) 1)) = some
      (⟨1298536693968335000543018268⟩ : LGF) := by
  decide +kernel

theorem lg00LowRes_388_1 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 20))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [4,
      2])).poly lg00CharP20 (lg00CharP20.supNormUp lg00Cert.weight) 1 =
      (⟨1298536693968335000543018268⟩ : LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 100 [lg00LowCh_x388_1_3_0,
      lg00LowCh_x388_1_3_1, lg00LowCh_x388_1_3_2, lg00LowCh_x388_1_3_3, lg00LowCh_x388_1_3_4,
      lg00LowCh_x388_1_3_5, lg00LowCh_x388_1_3_6])])
    (forall_fin4 lg00LowCv_x388_1_0 lg00LowCv_x388_1_1 lg00LowCv_x388_1_2 lg00LowCv_x388_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_x388_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_x388_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_x388_1_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00LowPg_x388_1_3_0 (AllP.cons lg00LowPg_x388_1_3_1 (AllP.cons
      lg00LowPg_x388_1_3_2 AllP.nil)))))
    (forall_fin4 lg00LowPrt_x388_1_0 lg00LowPrt_x388_1_1 lg00LowPrt_x388_1_2 lg00LowPrt_x388_1_3)
    lg00LowResv_388_1

end KAM.LG00Cert
