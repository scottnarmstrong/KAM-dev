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
public import KAM.LG00Cert.Full.T132
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 133 (generated)

Pieces: Cx140_1_3_3 (chunk), Cx140_1_3_4 (chunk), Cx140_1_3_5 (chunk), Cx140_1_3_6 (chunk),
  Hx140_1_3 (head), Rx140_1_3 (part), Xv140_1 (decide), Xr140_1 (residual), Xwv140 (decide), Xw140
  (radius), Sv140 (decide), S140 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_x140_1_3_3 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 1]
      3 103 4500 lg00FullCh_x140_1_3_3 = true := by
  decide +kernel

theorem lg00FullCk_x140_1_3_4 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 1]
      3 103 6000 lg00FullCh_x140_1_3_4 = true := by
  decide +kernel

theorem lg00FullCk_x140_1_3_5 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 1]
      3 103 7500 lg00FullCh_x140_1_3_5 = true := by
  decide +kernel

theorem lg00FullCk_x140_1_3_6 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) lg00Cert.weight [1, 1]
      3 103 9000 lg00FullCh_x140_1_3_6 = true := by
  decide +kernel

theorem lg00FullHd_x140_1_3 :
    partHeadOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP9.negP)
      3 128 103 9856 (chunksLen [lg00FullCh_x140_1_3_0, lg00FullCh_x140_1_3_1,
        lg00FullCh_x140_1_3_2, lg00FullCh_x140_1_3_3, lg00FullCh_x140_1_3_4, lg00FullCh_x140_1_3_5,
        lg00FullCh_x140_1_3_6]) = true := by
  decide +kernel

theorem lg00FullPrt_x140_1_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1,
      1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP9.negP)
      3 = some (chunksPart lg00Cert.weight 128 103 [lg00FullCh_x140_1_3_0, lg00FullCh_x140_1_3_1,
        lg00FullCh_x140_1_3_2, lg00FullCh_x140_1_3_3, lg00FullCh_x140_1_3_4, lg00FullCh_x140_1_3_5,
        lg00FullCh_x140_1_3_6]) :=
  realPart_of_chunks lg00FullHd_x140_1_3 (ChunksOk.cons lg00FullCk_x140_1_3_0 (ChunksOk.cons
    lg00FullCk_x140_1_3_1 (ChunksOk.cons lg00FullCk_x140_1_3_2 (ChunksOk.cons lg00FullCk_x140_1_3_3
    (ChunksOk.cons lg00FullCk_x140_1_3_4 (ChunksOk.cons lg00FullCk_x140_1_3_5 (ChunksOk.cons
    lg00FullCk_x140_1_3_6 ChunksOk.nil)))))))

theorem lg00FullResv_140_1 :
    ((polyProductParts (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, -4])).poly.terms.filterMap (derivItem 1))) lg00CharP9.negP ![([],
      0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 103 [lg00FullCh_x140_1_3_0,
      lg00FullCh_x140_1_3_1, lg00FullCh_x140_1_3_2, lg00FullCh_x140_1_3_3, lg00FullCh_x140_1_3_4,
      lg00FullCh_x140_1_3_5, lg00FullCh_x140_1_3_6])]).map (expResidualOf lg00Cert.weight
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      -4])).poly lg00CharP9 (lg00CharP9.supNormUp lg00Cert.weight) 1)) = some
      (⟨1484113845847539224⟩ : LGF) := by
  decide +kernel

theorem lg00FullRes_140_1 :
    expResidualUp lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 9))
      (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      -4])).poly lg00CharP9 (lg00CharP9.supNormUp lg00Cert.weight) 1 = (⟨1484113845847539224⟩ :
      LGF) :=
  expResidualUp_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0, 1, 2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 103 [lg00FullCh_x140_1_3_0,
      lg00FullCh_x140_1_3_1, lg00FullCh_x140_1_3_2, lg00FullCh_x140_1_3_3, lg00FullCh_x140_1_3_4,
      lg00FullCh_x140_1_3_5, lg00FullCh_x140_1_3_6])])
    (forall_fin4 lg00FullCv_x140_1_0 lg00FullCv_x140_1_1 lg00FullCv_x140_1_2 lg00FullCv_x140_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_x140_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_x140_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_x140_1_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_x140_1_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_x140_1_0 lg00FullPrt_x140_1_1 lg00FullPrt_x140_1_2
      lg00FullPrt_x140_1_3)
    lg00FullResv_140_1

theorem lg00FullRadv_140 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 9)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [2, -4])) ⟨lg00CharP9, 8, 60⟩ (fun j => [(⟨1111022927514633216⟩ : LGF),
      (⟨1484113845847539224⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨3618327152290162141⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_140 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, -4]) = some (⟨3618327152290162141⟩ : LGF) :=
  charWitRadius_eq (c := 9) (E := ⟨lg00CharP9, 8, 60⟩) (rs := (fun j => [(⟨1111022927514633216⟩ :
    LGF), (⟨1484113845847539224⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_140_0 lg00FullRes_140_1) lg00FullRadv_140

theorem lg00FullSv_140 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 140 (.char [2, -4]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [2, -4] (⟨3618327152290162141⟩ : LGF)
      (⟨3618327152290162141⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_140 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 140 = true :=
  segOk_of_oneSegOk (op := .char [2, -4]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [2, -4] (⟨3618327152290162141⟩ : LGF) (⟨3618327152290162141⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_140)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_140

end KAM.LG00Cert
