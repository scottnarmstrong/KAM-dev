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
public import KAM.LG00Cert.Full.T492
public import KAM.LG00Cert.Full.T493
public import KAM.LG00Cert.Full.T494
public import KAM.LG00Cert.Full.T495
public import KAM.LG00Cert.Full.T496
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 497 (generated)

Pieces: Iwv315 (decide), Iw315 (radius), Sv315 (decide), S315 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_315 :
    ((mulParts lg00Cert.weight (lg00Cert.cfgFull.forWitness 2 0) [2] (CertModel.mk 0
      (lg00Cert.wit.invWit.getD 0 ⟨[]⟩) (CertArith.ofInt 0)) (CertModel.mk 0 (lg00CkptFull.slotPair
      lg00Cert.weight 2745).1.poly (lg00CkptFull.slotPair lg00Cert.weight 2745).1.rad)
      ![(chunksPart lg00Cert.weight 128 84 [lg00FullCh_i315_0_0, lg00FullCh_i315_0_1,
      lg00FullCh_i315_0_2, lg00FullCh_i315_0_3, lg00FullCh_i315_0_4]), ([], 0), ([], 0), ([],
      0)]).bind (invRadiusOf lg00Cert.weight (lg00Cert.wit.invWit.getD 0 ⟨[]⟩))) = some
      (⟨29625777296361553⟩ : LGF) := by
  decide +kernel

theorem lg00FullRad_315 :
    (lg00Cert.wit.invWit[0]?.bind fun Q => invWitnessRadius 2 lg00Cert.weight
      (lg00Cert.cfgFull.forWitness 2 0) (lg00CkptFull.slotPair lg00Cert.weight 2745).1 Q) = some
      (⟨29625777296361553⟩ : LGF) :=
  invRad_of_get (Q := lg00Cert.wit.invWit.getD 0 ⟨[]⟩) rfl
    (invWitnessRadius_eq_of_parts
      (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
      (R := ![(chunksPart lg00Cert.weight 128 84 [lg00FullCh_i315_0_0, lg00FullCh_i315_0_1,
        lg00FullCh_i315_0_2, lg00FullCh_i315_0_3, lg00FullCh_i315_0_4]), ([], 0), ([], 0), ([],
        0)])
      (forall_fin4 lg00FullCv_i315_0 lg00FullCv_i315_1 lg00FullCv_i315_2 lg00FullCv_i315_3)
      (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_i315_0_0 (AllP.cons lg00FullPg_i315_0_1
        (AllP.cons lg00FullPg_i315_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_i315_1_0
        AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_i315_2_0 AllP.nil)) (AllP.mem (AllP.cons
        lg00FullPg_i315_3_0 AllP.nil)))
      (forall_fin4 lg00FullPrt_i315_0 lg00FullPrt_i315_1 lg00FullPrt_i315_2 lg00FullPrt_i315_3)
      lg00FullRadv_315)

theorem lg00FullSv_315 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 315 (.inv 2745) (invStepR lg00Cert.wit
      lg00Cert.weight lg00CkptFull 2745 (⟨29625777296361553⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_315 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 315 = true :=
  segOk_of_oneSegOk (op := .inv 2745) (F := invStepR lg00Cert.wit lg00Cert.weight lg00CkptFull 2745
    (⟨29625777296361553⟩ : LGF)) (composeStep_inv_of (j := 315) (len := 2746) lg00FullRad_315
    (by decide +kernel)) lg00FullSv_315

end KAM.LG00Cert
