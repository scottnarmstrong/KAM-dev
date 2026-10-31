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
public import KAM.LG00Cert.Low.T806
public import KAM.LG00Cert.Low.T807
public import KAM.LG00Cert.Low.T808
public import KAM.LG00Cert.Low.T809
public import KAM.LG00Cert.Low.T810
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 811 (generated)

Pieces: Iwv467 (decide), Iw467 (radius), Sv467 (decide), S467 (segment), Cvp468_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_467 :
    ((mulParts lg00Cert.weight (lg00Cert.cfgLow.forWitness 2 0) [2] (CertModel.mk 0
      (lg00Cert.wit.invWit.getD 0 ⟨[]⟩) (CertArith.ofInt 0)) (CertModel.mk 0 (lg00CkptLow.slotPair
      lg00Cert.weight 2745).1.poly (lg00CkptLow.slotPair lg00Cert.weight 2745).1.rad) ![(chunksPart
      lg00Cert.weight 128 84 [lg00LowCh_i467_0_0, lg00LowCh_i467_0_1, lg00LowCh_i467_0_2,
      lg00LowCh_i467_0_3, lg00LowCh_i467_0_4]), ([], 0), ([], 0), ([], 0)]).bind (invRadiusOf
      lg00Cert.weight (lg00Cert.wit.invWit.getD 0 ⟨[]⟩))) = some (⟨601287866013290310686601742⟩ :
      LGF) := by
  decide +kernel

theorem lg00LowRad_467 :
    (lg00Cert.wit.invWit[0]?.bind fun Q => invWitnessRadius 2 lg00Cert.weight
      (lg00Cert.cfgLow.forWitness 2 0) (lg00CkptLow.slotPair lg00Cert.weight 2745).1 Q) = some
      (⟨601287866013290310686601742⟩ : LGF) :=
  invRad_of_get (Q := lg00Cert.wit.invWit.getD 0 ⟨[]⟩) rfl
    (invWitnessRadius_eq_of_parts
      (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
      (R := ![(chunksPart lg00Cert.weight 128 84 [lg00LowCh_i467_0_0, lg00LowCh_i467_0_1,
        lg00LowCh_i467_0_2, lg00LowCh_i467_0_3, lg00LowCh_i467_0_4]), ([], 0), ([], 0), ([], 0)])
      (forall_fin4 lg00LowCv_i467_0 lg00LowCv_i467_1 lg00LowCv_i467_2 lg00LowCv_i467_3)
      (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_i467_0_0 (AllP.cons lg00LowPg_i467_0_1 (AllP.cons
        lg00LowPg_i467_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_i467_1_0 AllP.nil))
        (AllP.mem (AllP.cons lg00LowPg_i467_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_i467_3_0
        AllP.nil)))
      (forall_fin4 lg00LowPrt_i467_0 lg00LowPrt_i467_1 lg00LowPrt_i467_2 lg00LowPrt_i467_3)
      lg00LowRadv_467)

theorem lg00LowSv_467 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 467 (.inv 2745) (invStepR lg00Cert.wit
      lg00Cert.weight lg00CkptLow 2745 (⟨601287866013290310686601742⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_467 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 467 = true :=
  segOk_of_oneSegOk (op := .inv 2745) (F := invStepR lg00Cert.wit lg00Cert.weight lg00CkptLow 2745
    (⟨601287866013290310686601742⟩ : LGF)) (composeStep_inv_of (j := 467) (len := 2746)
    lg00LowRad_467 (by decide +kernel)) lg00LowSv_467

theorem lg00LowCv_p468_0 :
    coverOk lg00Cert.cfgLow [0, 2747] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
