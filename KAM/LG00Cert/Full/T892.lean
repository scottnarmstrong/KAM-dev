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
public import KAM.LG00Cert.Full.D21
public import KAM.LG00Cert.Full.T887
public import KAM.LG00Cert.Full.T888
public import KAM.LG00Cert.Full.T889
public import KAM.LG00Cert.Full.T891
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 892 (generated)

Pieces: Xv567_0 (decide), Xr567_0 (residual), Cvx567_1_0 (decide), Gx567_1_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullResv_567_0 :
    ((polyProductParts (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1, 0]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [3, 3])).poly.terms.filterMap (derivItem 0))) lg00CharP17.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 102 [lg00FullCh_x567_0_3_0,
      lg00FullCh_x567_0_3_1, lg00FullCh_x567_0_3_2, lg00FullCh_x567_0_3_3, lg00FullCh_x567_0_3_4,
      lg00FullCh_x567_0_3_5, lg00FullCh_x567_0_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [3,
      3])).poly lg00CharP17 (lg00CharP17.supNormUp lg00Cert.weight) 0)) = some
      (⟨949832540044434072⟩ : LGF) := by
  decide +kernel

theorem lg00FullRes_567_0 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 17))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [3,
      3])).poly lg00CharP17 (lg00CharP17.supNormUp lg00Cert.weight) 0 = (⟨949832540044434072⟩ :
      LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 102 [lg00FullCh_x567_0_3_0,
      lg00FullCh_x567_0_3_1, lg00FullCh_x567_0_3_2, lg00FullCh_x567_0_3_3, lg00FullCh_x567_0_3_4,
      lg00FullCh_x567_0_3_5, lg00FullCh_x567_0_3_6])])
    (forall_fin4 lg00FullCv_x567_0_0 lg00FullCv_x567_0_1 lg00FullCv_x567_0_2 lg00FullCv_x567_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_x567_0_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_x567_0_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_x567_0_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_x567_0_3_0 (AllP.cons lg00FullPg_x567_0_3_1 (AllP.cons
      lg00FullPg_x567_0_3_2 AllP.nil)))))
    (forall_fin4 lg00FullPrt_x567_0_0 lg00FullPrt_x567_0_1 lg00FullPrt_x567_0_2
      lg00FullPrt_x567_0_3)
    lg00FullResv_567_0

theorem lg00FullCv_x567_1_0 :
    coverOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1, 1] 0 [[0]] = true
    := by
  decide +kernel

theorem lg00FullPg_x567_1_0_0 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 17)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [3, 3])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP17.negP)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
