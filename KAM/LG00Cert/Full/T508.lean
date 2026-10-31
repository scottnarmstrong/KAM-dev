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
public import KAM.LG00Cert.Full.T503
public import KAM.LG00Cert.Full.T504
public import KAM.LG00Cert.Full.T505
public import KAM.LG00Cert.Full.T507
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 508 (generated)

Pieces: Ri319_3 (part), Iwv319 (decide), Iw319 (radius), Sv319 (decide), S319 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_i319_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2772).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullRadv_319 :
    ((mulParts lg00Cert.weight (lg00Cert.cfgFull.forWitness 2 1) [2] (CertModel.mk 0
      (lg00Cert.wit.invWit.getD 1 ⟨[]⟩) (CertArith.ofInt 0)) (CertModel.mk 0 (lg00CkptFull.slotPair
      lg00Cert.weight 2772).1.poly (lg00CkptFull.slotPair lg00Cert.weight 2772).1.rad)
      ![(chunksPart lg00Cert.weight 128 102 [lg00FullCh_i319_0_0, lg00FullCh_i319_0_1,
      lg00FullCh_i319_0_2, lg00FullCh_i319_0_3, lg00FullCh_i319_0_4, lg00FullCh_i319_0_5,
      lg00FullCh_i319_0_6]), ([], 0), ([], 0), ([], 0)]).bind (invRadiusOf lg00Cert.weight
      (lg00Cert.wit.invWit.getD 1 ⟨[]⟩))) = some (⟨57956078493023394⟩ : LGF) := by
  decide +kernel

theorem lg00FullRad_319 :
    (lg00Cert.wit.invWit[1]?.bind fun Q => invWitnessRadius 2 lg00Cert.weight
      (lg00Cert.cfgFull.forWitness 2 1) (lg00CkptFull.slotPair lg00Cert.weight 2772).1 Q) = some
      (⟨57956078493023394⟩ : LGF) :=
  invRad_of_get (Q := lg00Cert.wit.invWit.getD 1 ⟨[]⟩) rfl
    (invWitnessRadius_eq_of_parts
      (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
      (R := ![(chunksPart lg00Cert.weight 128 102 [lg00FullCh_i319_0_0, lg00FullCh_i319_0_1,
        lg00FullCh_i319_0_2, lg00FullCh_i319_0_3, lg00FullCh_i319_0_4, lg00FullCh_i319_0_5,
        lg00FullCh_i319_0_6]), ([], 0), ([], 0), ([], 0)])
      (forall_fin4 lg00FullCv_i319_0 lg00FullCv_i319_1 lg00FullCv_i319_2 lg00FullCv_i319_3)
      (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_i319_0_0 (AllP.cons lg00FullPg_i319_0_1
        (AllP.cons lg00FullPg_i319_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_i319_1_0
        AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_i319_2_0 AllP.nil)) (AllP.mem (AllP.cons
        lg00FullPg_i319_3_0 AllP.nil)))
      (forall_fin4 lg00FullPrt_i319_0 lg00FullPrt_i319_1 lg00FullPrt_i319_2 lg00FullPrt_i319_3)
      lg00FullRadv_319)

theorem lg00FullSv_319 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 319 (.inv 2772) (invStepR lg00Cert.wit
      lg00Cert.weight lg00CkptFull 2772 (⟨57956078493023394⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_319 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 319 = true :=
  segOk_of_oneSegOk (op := .inv 2772) (F := invStepR lg00Cert.wit lg00Cert.weight lg00CkptFull 2772
    (⟨57956078493023394⟩ : LGF)) (composeStep_inv_of (j := 319) (len := 2773) lg00FullRad_319
    (by decide +kernel)) lg00FullSv_319

end KAM.LG00Cert
