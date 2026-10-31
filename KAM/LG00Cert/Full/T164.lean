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
public import KAM.LG00Cert.Full.D7
public import KAM.LG00Cert.Full.T162
public import KAM.LG00Cert.Full.T163
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 164 (generated)

Pieces: Cx173_1_3_6 (chunk), Hx173_1_3 (head), Rx173_1_3 (part), Xv173_1 (decide), Xr173_1
  (residual), Xwv173 (decide), Xw173 (radius), Sv173 (decide), S173 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_x173_1_3_6 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) lg00Cert.weight [1,
      1] 3 104 9000 lg00FullCh_x173_1_3_6 = true := by
  decide +kernel

theorem lg00FullHd_x173_1_3 :
    partHeadOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      3 128 104 112 (chunksLen [lg00FullCh_x173_1_3_0, lg00FullCh_x173_1_3_1,
        lg00FullCh_x173_1_3_2, lg00FullCh_x173_1_3_3, lg00FullCh_x173_1_3_4, lg00FullCh_x173_1_3_5,
        lg00FullCh_x173_1_3_6]) = true := by
  decide +kernel

theorem lg00FullPrt_x173_1_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP13.negP)
      3 = some (chunksPart lg00Cert.weight 128 104 [lg00FullCh_x173_1_3_0, lg00FullCh_x173_1_3_1,
        lg00FullCh_x173_1_3_2, lg00FullCh_x173_1_3_3, lg00FullCh_x173_1_3_4, lg00FullCh_x173_1_3_5,
        lg00FullCh_x173_1_3_6]) :=
  realPart_of_chunks lg00FullHd_x173_1_3 (ChunksOk.cons lg00FullCk_x173_1_3_0 (ChunksOk.cons
    lg00FullCk_x173_1_3_1 (ChunksOk.cons lg00FullCk_x173_1_3_2 (ChunksOk.cons lg00FullCk_x173_1_3_3
    (ChunksOk.cons lg00FullCk_x173_1_3_4 (ChunksOk.cons lg00FullCk_x173_1_3_5 (ChunksOk.cons
    lg00FullCk_x173_1_3_6 ChunksOk.nil)))))))

theorem lg00FullResv_173_1 :
    ((polyProductParts (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, 4])).poly.terms.filterMap (derivItem 1))) lg00CharP13.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 104 [lg00FullCh_x173_1_3_0,
      lg00FullCh_x173_1_3_1, lg00FullCh_x173_1_3_2, lg00FullCh_x173_1_3_3, lg00FullCh_x173_1_3_4,
      lg00FullCh_x173_1_3_5, lg00FullCh_x173_1_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      4])).poly lg00CharP13 (lg00CharP13.supNormUp lg00Cert.weight) 1)) = some
      (⟨1665744581635290928⟩ : LGF) := by
  decide +kernel

theorem lg00FullRes_173_1 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 13))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      4])).poly lg00CharP13 (lg00CharP13.supNormUp lg00Cert.weight) 1 = (⟨1665744581635290928⟩ :
      LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0, 1, 2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 104 [lg00FullCh_x173_1_3_0,
      lg00FullCh_x173_1_3_1, lg00FullCh_x173_1_3_2, lg00FullCh_x173_1_3_3, lg00FullCh_x173_1_3_4,
      lg00FullCh_x173_1_3_5, lg00FullCh_x173_1_3_6])])
    (forall_fin4 lg00FullCv_x173_1_0 lg00FullCv_x173_1_1 lg00FullCv_x173_1_2 lg00FullCv_x173_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_x173_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_x173_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_x173_1_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_x173_1_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_x173_1_0 lg00FullPrt_x173_1_1 lg00FullPrt_x173_1_2
      lg00FullPrt_x173_1_3)
    lg00FullResv_173_1

theorem lg00FullRadv_173 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 13)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [2, 4])) ⟨lg00CharP13, 8, 60⟩ (fun j => [(⟨1309837478119947386⟩ : LGF),
      (⟨1665744581635290928⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨5358522413632549171⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_173 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, 4]) = some (⟨5358522413632549171⟩ : LGF) :=
  charWitRadius_eq (c := 13) (E := ⟨lg00CharP13, 8, 60⟩) (rs := (fun j => [(⟨1309837478119947386⟩ :
    LGF), (⟨1665744581635290928⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_173_0 lg00FullRes_173_1) lg00FullRadv_173

theorem lg00FullSv_173 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 173 (.char [2, 4]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [2, 4] (⟨5358522413632549171⟩ : LGF)
      (⟨5358522413632549171⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_173 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 173 = true :=
  segOk_of_oneSegOk (op := .char [2, 4]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [2, 4] (⟨5358522413632549171⟩ : LGF) (⟨5358522413632549171⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_173)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_173

end KAM.LG00Cert
