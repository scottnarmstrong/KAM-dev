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
public import KAM.LG00Cert.Full.D10
public import KAM.LG00Cert.Full.D11
public import KAM.LG00Cert.Full.T363
public import KAM.LG00Cert.Full.T364
public import KAM.LG00Cert.Full.T365
public import KAM.LG00Cert.Full.T366
public import KAM.LG00Cert.Full.T367
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 368 (generated)

Pieces: Xv249_1 (decide), Xr249_1 (residual).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullResv_249_1 :
    ((polyProductParts (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [4, -2])).poly.terms.filterMap (derivItem 1))) lg00CharP18.negP
      ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 99 [lg00FullCh_x249_1_3_0,
      lg00FullCh_x249_1_3_1, lg00FullCh_x249_1_3_2, lg00FullCh_x249_1_3_3, lg00FullCh_x249_1_3_4,
      lg00FullCh_x249_1_3_5, lg00FullCh_x249_1_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [4,
      -2])).poly lg00CharP18 (lg00CharP18.supNormUp lg00Cert.weight) 1)) = some
      (⟨1543759348491120294⟩ : LGF) := by
  decide +kernel

theorem lg00FullRes_249_1 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [4,
      -2])).poly lg00CharP18 (lg00CharP18.supNormUp lg00Cert.weight) 1 = (⟨1543759348491120294⟩ :
      LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 99 [lg00FullCh_x249_1_3_0,
      lg00FullCh_x249_1_3_1, lg00FullCh_x249_1_3_2, lg00FullCh_x249_1_3_3, lg00FullCh_x249_1_3_4,
      lg00FullCh_x249_1_3_5, lg00FullCh_x249_1_3_6])])
    (forall_fin4 lg00FullCv_x249_1_0 lg00FullCv_x249_1_1 lg00FullCv_x249_1_2 lg00FullCv_x249_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_x249_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_x249_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_x249_1_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_x249_1_3_0 (AllP.cons lg00FullPg_x249_1_3_1 (AllP.cons
      lg00FullPg_x249_1_3_2 AllP.nil)))))
    (forall_fin4 lg00FullPrt_x249_1_0 lg00FullPrt_x249_1_1 lg00FullPrt_x249_1_2
      lg00FullPrt_x249_1_3)
    lg00FullResv_249_1

end KAM.LG00Cert
