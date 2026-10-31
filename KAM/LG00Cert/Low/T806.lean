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
public import KAM.LG00Cert.Low.D12
public import KAM.LG00Cert.Low.T802
public import KAM.LG00Cert.Low.T803
public import KAM.LG00Cert.Low.T804
public import KAM.LG00Cert.Low.T805
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 806 (generated)

Pieces: Qwv466 (decide), Qw466 (radius), Sv466 (decide), S466 (segment), Cvi467_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_466 :
    ((mulParts lg00Cert.weight (lg00Cert.cfgLow.forWitness 3 2745) [3] (SqrtWitness.model
      (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2) (SqrtWitness.model
      (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2) ![(chunksPart lg00Cert.weight 128 84
      [lg00LowCh_q466_0_0, lg00LowCh_q466_0_1, lg00LowCh_q466_0_2, lg00LowCh_q466_0_3,
      lg00LowCh_q466_0_4]), ([], 0), ([], 0), ([], 0)]).bind (sqrtRadiusOf 2 lg00Cert.weight
      (lg00Cert.cfgLow.forWitness 3 2745) (CertModel.toDeg lg00Cert.weight lg00Cert.piEnc 0
      (lg00CkptLow.slotPair lg00Cert.weight 2744).1) (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0,
      0⟩)).2)) = some (⟨309962120157976523220722366⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_466 :
    ((lg00Cert.wit.sqrtWit.find? (fun e => e.1 == 2745)).bind fun e => sqrtWitnessRadius 2
      lg00Cert.weight (lg00Cert.cfgLow.forWitness 3 2745) (CertModel.toDeg lg00Cert.weight
      lg00Cert.piEnc 0 (lg00CkptLow.slotPair lg00Cert.weight 2744).1) e.2) = some
      (⟨309962120157976523220722366⟩ : LGF) :=
  sqrtRad_of_find (e := lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)) rfl
    (sqrtWitnessRadius_eq_of_parts
      (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
      (R := ![(chunksPart lg00Cert.weight 128 84 [lg00LowCh_q466_0_0, lg00LowCh_q466_0_1,
        lg00LowCh_q466_0_2, lg00LowCh_q466_0_3, lg00LowCh_q466_0_4]), ([], 0), ([], 0), ([], 0)])
      (forall_fin4 lg00LowCv_q466_0 lg00LowCv_q466_1 lg00LowCv_q466_2 lg00LowCv_q466_3)
      (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_q466_0_0 (AllP.cons lg00LowPg_q466_0_1 (AllP.cons
        lg00LowPg_q466_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_q466_1_0 AllP.nil))
        (AllP.mem (AllP.cons lg00LowPg_q466_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_q466_3_0
        AllP.nil)))
      (forall_fin4 lg00LowPrt_q466_0 lg00LowPrt_q466_1 lg00LowPrt_q466_2 lg00LowPrt_q466_3)
      lg00LowRadv_466)

theorem lg00LowSv_466 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 466 (.sqrt 2744) (sqrtStepR lg00Cert.wit
      lg00Cert.weight lg00CkptLow (⟨309962120157976523220722366⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_466 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 466 = true :=
  segOk_of_oneSegOk (op := .sqrt 2744) (F := sqrtStepR lg00Cert.wit lg00Cert.weight lg00CkptLow
    (⟨309962120157976523220722366⟩ : LGF)) (composeStep_sqrt_of (j := 466) (len := 2745) (nInv :=
    0) lg00LowRad_466 (by decide +kernel)) lg00LowSv_466

theorem lg00LowCv_i467_0 :
    coverOk (lg00Cert.cfgLow.forWitness 2 0) [2] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
