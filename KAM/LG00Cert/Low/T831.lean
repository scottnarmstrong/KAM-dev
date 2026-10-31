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
public import KAM.LG00Cert.Low.D13
public import KAM.LG00Cert.Low.T826
public import KAM.LG00Cert.Low.T827
public import KAM.LG00Cert.Low.T828
public import KAM.LG00Cert.Low.T830
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 831 (generated)

Pieces: Ri473_3 (part), Iwv473 (decide), Iw473 (radius), Sv473 (decide), S473 (segment), Cvp474_0
  (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_i473_3 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowRadv_473 :
    ((mulParts lg00Cert.weight (lg00Cert.cfgLow.forWitness 2 1) [2] (CertModel.mk 0
      (lg00Cert.wit.invWit.getD 1 ⟨[]⟩) (CertArith.ofInt 0)) (CertModel.mk 0 (lg00CkptLow.slotPair
      lg00Cert.weight 2772).1.poly (lg00CkptLow.slotPair lg00Cert.weight 2772).1.rad) ![(chunksPart
      lg00Cert.weight 128 102 [lg00LowCh_i473_0_0, lg00LowCh_i473_0_1, lg00LowCh_i473_0_2,
      lg00LowCh_i473_0_3, lg00LowCh_i473_0_4, lg00LowCh_i473_0_5, lg00LowCh_i473_0_6]), ([], 0),
      ([], 0), ([], 0)]).bind (invRadiusOf lg00Cert.weight (lg00Cert.wit.invWit.getD 1 ⟨[]⟩))) =
      some (⟨506961350225708675631337250⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_473 :
    (lg00Cert.wit.invWit[1]?.bind fun Q => invWitnessRadius 2 lg00Cert.weight
      (lg00Cert.cfgLow.forWitness 2 1) (lg00CkptLow.slotPair lg00Cert.weight 2772).1 Q) = some
      (⟨506961350225708675631337250⟩ : LGF) :=
  invRad_of_get (Q := lg00Cert.wit.invWit.getD 1 ⟨[]⟩) rfl
    (invWitnessRadius_eq_of_parts
      (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
      (R := ![(chunksPart lg00Cert.weight 128 102 [lg00LowCh_i473_0_0, lg00LowCh_i473_0_1,
        lg00LowCh_i473_0_2, lg00LowCh_i473_0_3, lg00LowCh_i473_0_4, lg00LowCh_i473_0_5,
        lg00LowCh_i473_0_6]), ([], 0), ([], 0), ([], 0)])
      (forall_fin4 lg00LowCv_i473_0 lg00LowCv_i473_1 lg00LowCv_i473_2 lg00LowCv_i473_3)
      (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_i473_0_0 (AllP.cons lg00LowPg_i473_0_1 (AllP.cons
        lg00LowPg_i473_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_i473_1_0 AllP.nil))
        (AllP.mem (AllP.cons lg00LowPg_i473_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_i473_3_0
        AllP.nil)))
      (forall_fin4 lg00LowPrt_i473_0 lg00LowPrt_i473_1 lg00LowPrt_i473_2 lg00LowPrt_i473_3)
      lg00LowRadv_473)

theorem lg00LowSv_473 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 473 (.inv 2772) (invStepR lg00Cert.wit
      lg00Cert.weight lg00CkptLow 2772 (⟨506961350225708675631337250⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_473 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 473 = true :=
  segOk_of_oneSegOk (op := .inv 2772) (F := invStepR lg00Cert.wit lg00Cert.weight lg00CkptLow 2772
    (⟨506961350225708675631337250⟩ : LGF)) (composeStep_inv_of (j := 473) (len := 2773)
    lg00LowRad_473 (by decide +kernel)) lg00LowSv_473

theorem lg00LowCv_p474_0 :
    coverOk lg00Cert.cfgLow [0, 2774] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
