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
public import KAM.LG00Cert.Low.D11
public import KAM.LG00Cert.Low.T763
public import KAM.LG00Cert.Low.T764
public import KAM.LG00Cert.Low.T765
public import KAM.LG00Cert.Low.T766
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 767 (generated)

Pieces: Xv449_0 (decide), Xr449_0 (residual), Cvx449_1_0 (decide), Gx449_1_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowResv_449_0 :
    ((polyProductParts (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 23)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [6, 0])).poly.terms.filterMap (derivItem 0))) lg00CharP23.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 94 [lg00LowCh_x449_0_3_0,
      lg00LowCh_x449_0_3_1, lg00LowCh_x449_0_3_2, lg00LowCh_x449_0_3_3, lg00LowCh_x449_0_3_4,
      lg00LowCh_x449_0_3_5])]).map (expResidualOf lg00Cert.weight (charPhaseModel 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [6, 0])).poly lg00CharP23
      (lg00CharP23.supNormUp lg00Cert.weight) 0)) = some (⟨1665244661244987798076116818⟩ : LGF)
    := by
  decide +kernel

theorem lg00LowRes_449_0 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 23))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [6,
      0])).poly lg00CharP23 (lg00CharP23.supNormUp lg00Cert.weight) 0 =
      (⟨1665244661244987798076116818⟩ : LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 94 [lg00LowCh_x449_0_3_0,
      lg00LowCh_x449_0_3_1, lg00LowCh_x449_0_3_2, lg00LowCh_x449_0_3_3, lg00LowCh_x449_0_3_4,
      lg00LowCh_x449_0_3_5])])
    (forall_fin4 lg00LowCv_x449_0_0 lg00LowCv_x449_0_1 lg00LowCv_x449_0_2 lg00LowCv_x449_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_x449_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_x449_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_x449_0_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00LowPg_x449_0_3_0 (AllP.cons lg00LowPg_x449_0_3_1 (AllP.cons
      lg00LowPg_x449_0_3_2 AllP.nil)))))
    (forall_fin4 lg00LowPrt_x449_0_0 lg00LowPrt_x449_0_1 lg00LowPrt_x449_0_2 lg00LowPrt_x449_0_3)
    lg00LowResv_449_0

theorem lg00LowCv_x449_1_0 :
    coverOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 23)) [1, 1] 0 [[0]] = true
    := by
  decide +kernel

theorem lg00LowPg_x449_1_0_0 :
    groupOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 23)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [6, 0])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP23.negP)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
