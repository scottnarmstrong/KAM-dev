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
public import KAM.LG00Cert.Full.D18
public import KAM.LG00Cert.Full.T698
public import KAM.LG00Cert.Full.T699
public import KAM.LG00Cert.Full.T700
public import KAM.LG00Cert.Full.T701
public import KAM.LG00Cert.Full.T702
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 703 (generated)

Pieces: Hx441_1_3 (head), Rx441_1_3 (part), Xv441_1 (decide), Xr441_1 (residual).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullHd_x441_1_3 :
    partHeadOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, 5])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP8.negP)
      3 128 105 113 (chunksLen [lg00FullCh_x441_1_3_0, lg00FullCh_x441_1_3_1,
        lg00FullCh_x441_1_3_2, lg00FullCh_x441_1_3_3, lg00FullCh_x441_1_3_4, lg00FullCh_x441_1_3_5,
        lg00FullCh_x441_1_3_6]) = true := by
  decide +kernel

theorem lg00FullPrt_x441_1_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [1, 5])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP8.negP)
      3 = some (chunksPart lg00Cert.weight 128 105 [lg00FullCh_x441_1_3_0, lg00FullCh_x441_1_3_1,
        lg00FullCh_x441_1_3_2, lg00FullCh_x441_1_3_3, lg00FullCh_x441_1_3_4, lg00FullCh_x441_1_3_5,
        lg00FullCh_x441_1_3_6]) :=
  realPart_of_chunks lg00FullHd_x441_1_3 (ChunksOk.cons lg00FullCk_x441_1_3_0 (ChunksOk.cons
    lg00FullCk_x441_1_3_1 (ChunksOk.cons lg00FullCk_x441_1_3_2 (ChunksOk.cons lg00FullCk_x441_1_3_3
    (ChunksOk.cons lg00FullCk_x441_1_3_4 (ChunksOk.cons lg00FullCk_x441_1_3_5 (ChunksOk.cons
    lg00FullCk_x441_1_3_6 ChunksOk.nil)))))))

theorem lg00FullResv_441_1 :
    ((polyProductParts (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, 5])).poly.terms.filterMap (derivItem 1))) lg00CharP8.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 105 [lg00FullCh_x441_1_3_0,
      lg00FullCh_x441_1_3_1, lg00FullCh_x441_1_3_2, lg00FullCh_x441_1_3_3, lg00FullCh_x441_1_3_4,
      lg00FullCh_x441_1_3_5, lg00FullCh_x441_1_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      5])).poly lg00CharP8 (lg00CharP8.supNormUp lg00Cert.weight) 1)) = some (⟨1542754182143437263⟩
      : LGF) := by
  decide +kernel

theorem lg00FullRes_441_1 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 8))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      5])).poly lg00CharP8 (lg00CharP8.supNormUp lg00Cert.weight) 1 = (⟨1542754182143437263⟩ : LGF)
      :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 105 [lg00FullCh_x441_1_3_0,
      lg00FullCh_x441_1_3_1, lg00FullCh_x441_1_3_2, lg00FullCh_x441_1_3_3, lg00FullCh_x441_1_3_4,
      lg00FullCh_x441_1_3_5, lg00FullCh_x441_1_3_6])])
    (forall_fin4 lg00FullCv_x441_1_0 lg00FullCv_x441_1_1 lg00FullCv_x441_1_2 lg00FullCv_x441_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_x441_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_x441_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_x441_1_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_x441_1_3_0 (AllP.cons lg00FullPg_x441_1_3_1 (AllP.cons
      lg00FullPg_x441_1_3_2 AllP.nil)))))
    (forall_fin4 lg00FullPrt_x441_1_0 lg00FullPrt_x441_1_1 lg00FullPrt_x441_1_2
      lg00FullPrt_x441_1_3)
    lg00FullResv_441_1

end KAM.LG00Cert
