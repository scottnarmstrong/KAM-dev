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
public import KAM.LG00Cert.Low.D16
public import KAM.LG00Cert.Low.T1051
public import KAM.LG00Cert.Low.T1052
public import KAM.LG00Cert.Low.T1053
public import KAM.LG00Cert.Low.T1055
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1056 (generated)

Pieces: Xv606_0 (decide), Xr606_0 (residual), Cvx606_1_0 (decide), Gx606_1_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowResv_606_0 :
    ((polyProductParts (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 3)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, -5])).poly.terms.filterMap (derivItem 0))) lg00CharP3.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 104 [lg00LowCh_x606_0_3_0,
      lg00LowCh_x606_0_3_1, lg00LowCh_x606_0_3_2, lg00LowCh_x606_0_3_3, lg00LowCh_x606_0_3_4,
      lg00LowCh_x606_0_3_5, lg00LowCh_x606_0_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      -5])).poly lg00CharP3 (lg00CharP3.supNormUp lg00Cert.weight) 0)) = some
      (⟨1329183466182644596266186163⟩ : LGF) := by
  decide +kernel

theorem lg00LowRes_606_0 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 3))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      -5])).poly lg00CharP3 (lg00CharP3.supNormUp lg00Cert.weight) 0 =
      (⟨1329183466182644596266186163⟩ : LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 104 [lg00LowCh_x606_0_3_0,
      lg00LowCh_x606_0_3_1, lg00LowCh_x606_0_3_2, lg00LowCh_x606_0_3_3, lg00LowCh_x606_0_3_4,
      lg00LowCh_x606_0_3_5, lg00LowCh_x606_0_3_6])])
    (forall_fin4 lg00LowCv_x606_0_0 lg00LowCv_x606_0_1 lg00LowCv_x606_0_2 lg00LowCv_x606_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_x606_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_x606_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_x606_0_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00LowPg_x606_0_3_0 (AllP.cons lg00LowPg_x606_0_3_1 (AllP.cons
      lg00LowPg_x606_0_3_2 AllP.nil)))))
    (forall_fin4 lg00LowPrt_x606_0_0 lg00LowPrt_x606_0_1 lg00LowPrt_x606_0_2 lg00LowPrt_x606_0_3)
    lg00LowResv_606_0

theorem lg00LowCv_x606_1_0 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 3)) [1, 1] 0 [[0]] = true
    := by
  decide +kernel

theorem lg00LowPg_x606_1_0_0 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 3)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, -5])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP3.negP)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
