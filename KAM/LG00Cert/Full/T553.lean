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
public import KAM.LG00Cert.Full.D15
public import KAM.LG00Cert.Full.D16
public import KAM.LG00Cert.Full.T548
public import KAM.LG00Cert.Full.T549
public import KAM.LG00Cert.Full.T550
public import KAM.LG00Cert.Full.T551
public import KAM.LG00Cert.Full.T552
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 553 (generated)

Pieces: Xv338_1 (decide), Xr338_1 (residual).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullResv_338_1 :
    ((polyProductParts (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 6)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, 1])).poly.terms.filterMap (derivItem 1))) lg00CharP6.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 98 [lg00FullCh_x338_1_3_0,
      lg00FullCh_x338_1_3_1, lg00FullCh_x338_1_3_2, lg00FullCh_x338_1_3_3, lg00FullCh_x338_1_3_4,
      lg00FullCh_x338_1_3_5, lg00FullCh_x338_1_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      1])).poly lg00CharP6 (lg00CharP6.supNormUp lg00Cert.weight) 1)) = some (⟨1249018412455411168⟩
      : LGF) := by
  decide +kernel

theorem lg00FullRes_338_1 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 6))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      1])).poly lg00CharP6 (lg00CharP6.supNormUp lg00Cert.weight) 1 = (⟨1249018412455411168⟩ : LGF)
      :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 98 [lg00FullCh_x338_1_3_0,
      lg00FullCh_x338_1_3_1, lg00FullCh_x338_1_3_2, lg00FullCh_x338_1_3_3, lg00FullCh_x338_1_3_4,
      lg00FullCh_x338_1_3_5, lg00FullCh_x338_1_3_6])])
    (forall_fin4 lg00FullCv_x338_1_0 lg00FullCv_x338_1_1 lg00FullCv_x338_1_2 lg00FullCv_x338_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_x338_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_x338_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_x338_1_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_x338_1_3_0 (AllP.cons lg00FullPg_x338_1_3_1 (AllP.cons
      lg00FullPg_x338_1_3_2 AllP.nil)))))
    (forall_fin4 lg00FullPrt_x338_1_0 lg00FullPrt_x338_1_1 lg00FullPrt_x338_1_2
      lg00FullPrt_x338_1_3)
    lg00FullResv_338_1

end KAM.LG00Cert
