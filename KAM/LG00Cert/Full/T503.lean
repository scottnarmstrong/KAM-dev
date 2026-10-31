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
public import KAM.LG00Cert.Full.D14
public import KAM.LG00Cert.Full.T498
public import KAM.LG00Cert.Full.T499
public import KAM.LG00Cert.Full.T500
public import KAM.LG00Cert.Full.T501
public import KAM.LG00Cert.Full.T502
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 503 (generated)

Pieces: Qwv318 (decide), Qw318 (radius), Sv318 (decide), S318 (segment), Cvi319_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_318 :
    ((mulParts lg00Cert.weight (lg00Cert.cfgFull.forWitness 3 2772) [3] (SqrtWitness.model
      (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2) (SqrtWitness.model
      (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2) ![(chunksPart lg00Cert.weight 128 100
      [lg00FullCh_q318_0_0, lg00FullCh_q318_0_1, lg00FullCh_q318_0_2, lg00FullCh_q318_0_3,
      lg00FullCh_q318_0_4, lg00FullCh_q318_0_5, lg00FullCh_q318_0_6]), ([], 0), ([], 0), ([],
      0)]).bind (sqrtRadiusOf 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 3 2772)
      (CertModel.toDeg lg00Cert.weight lg00Cert.piEnc 0 (lg00CkptFull.slotPair lg00Cert.weight
      2771).1) (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2)) = some (⟨29021568104501903⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_318 :
    ((lg00Cert.wit.sqrtWit.find? (fun e => e.1 == 2772)).bind fun e => sqrtWitnessRadius 2
      lg00Cert.weight (lg00Cert.cfgFull.forWitness 3 2772) (CertModel.toDeg lg00Cert.weight
      lg00Cert.piEnc 0 (lg00CkptFull.slotPair lg00Cert.weight 2771).1) e.2) = some
      (⟨29021568104501903⟩ : LGF) :=
  sqrtRad_of_find (e := lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)) rfl
    (sqrtWitnessRadius_eq_of_parts
      (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
      (R := ![(chunksPart lg00Cert.weight 128 100 [lg00FullCh_q318_0_0, lg00FullCh_q318_0_1,
        lg00FullCh_q318_0_2, lg00FullCh_q318_0_3, lg00FullCh_q318_0_4, lg00FullCh_q318_0_5,
        lg00FullCh_q318_0_6]), ([], 0), ([], 0), ([], 0)])
      (forall_fin4 lg00FullCv_q318_0 lg00FullCv_q318_1 lg00FullCv_q318_2 lg00FullCv_q318_3)
      (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_q318_0_0 (AllP.cons lg00FullPg_q318_0_1
        (AllP.cons lg00FullPg_q318_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_q318_1_0
        AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_q318_2_0 AllP.nil)) (AllP.mem (AllP.cons
        lg00FullPg_q318_3_0 AllP.nil)))
      (forall_fin4 lg00FullPrt_q318_0 lg00FullPrt_q318_1 lg00FullPrt_q318_2 lg00FullPrt_q318_3)
      lg00FullRadv_318)

theorem lg00FullSv_318 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 318 (.sqrt 2771) (sqrtStepR lg00Cert.wit
      lg00Cert.weight lg00CkptFull (⟨29021568104501903⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_318 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 318 = true :=
  segOk_of_oneSegOk (op := .sqrt 2771) (F := sqrtStepR lg00Cert.wit lg00Cert.weight lg00CkptFull
    (⟨29021568104501903⟩ : LGF)) (composeStep_sqrt_of (j := 318) (len := 2772) (nInv := 1)
    lg00FullRad_318 (by decide +kernel)) lg00FullSv_318

theorem lg00FullCv_i319_0 :
    coverOk (lg00Cert.cfgFull.forWitness 2 1) [2] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
