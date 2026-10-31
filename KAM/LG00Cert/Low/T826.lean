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
public import KAM.LG00Cert.Low.D13
public import KAM.LG00Cert.Low.T821
public import KAM.LG00Cert.Low.T822
public import KAM.LG00Cert.Low.T823
public import KAM.LG00Cert.Low.T824
public import KAM.LG00Cert.Low.T825
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 826 (generated)

Pieces: Qwv472 (decide), Qw472 (radius), Sv472 (decide), S472 (segment), Cvi473_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_472 :
    ((mulParts lg00Cert.weight (lg00Cert.cfgLow.forWitness 3 2772) [3] (SqrtWitness.model
      (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2) (SqrtWitness.model
      (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2) ![(chunksPart lg00Cert.weight 128 100
      [lg00LowCh_q472_0_0, lg00LowCh_q472_0_1, lg00LowCh_q472_0_2, lg00LowCh_q472_0_3,
      lg00LowCh_q472_0_4, lg00LowCh_q472_0_5, lg00LowCh_q472_0_6]), ([], 0), ([], 0), ([],
      0)]).bind (sqrtRadiusOf 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 3 2772)
      (CertModel.toDeg lg00Cert.weight lg00Cert.piEnc 0 (lg00CkptLow.slotPair lg00Cert.weight
      2771).1) (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2)) = some
      (⟨226235618766477166759222045⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_472 :
    ((lg00Cert.wit.sqrtWit.find? (fun e => e.1 == 2772)).bind fun e => sqrtWitnessRadius 2
      lg00Cert.weight (lg00Cert.cfgLow.forWitness 3 2772) (CertModel.toDeg lg00Cert.weight
      lg00Cert.piEnc 0 (lg00CkptLow.slotPair lg00Cert.weight 2771).1) e.2) = some
      (⟨226235618766477166759222045⟩ : LGF) :=
  sqrtRad_of_find (e := lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)) rfl
    (sqrtWitnessRadius_eq_of_parts
      (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
      (R := ![(chunksPart lg00Cert.weight 128 100 [lg00LowCh_q472_0_0, lg00LowCh_q472_0_1,
        lg00LowCh_q472_0_2, lg00LowCh_q472_0_3, lg00LowCh_q472_0_4, lg00LowCh_q472_0_5,
        lg00LowCh_q472_0_6]), ([], 0), ([], 0), ([], 0)])
      (forall_fin4 lg00LowCv_q472_0 lg00LowCv_q472_1 lg00LowCv_q472_2 lg00LowCv_q472_3)
      (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_q472_0_0 (AllP.cons lg00LowPg_q472_0_1 (AllP.cons
        lg00LowPg_q472_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_q472_1_0 AllP.nil))
        (AllP.mem (AllP.cons lg00LowPg_q472_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_q472_3_0
        AllP.nil)))
      (forall_fin4 lg00LowPrt_q472_0 lg00LowPrt_q472_1 lg00LowPrt_q472_2 lg00LowPrt_q472_3)
      lg00LowRadv_472)

theorem lg00LowSv_472 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 472 (.sqrt 2771) (sqrtStepR lg00Cert.wit
      lg00Cert.weight lg00CkptLow (⟨226235618766477166759222045⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_472 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 472 = true :=
  segOk_of_oneSegOk (op := .sqrt 2771) (F := sqrtStepR lg00Cert.wit lg00Cert.weight lg00CkptLow
    (⟨226235618766477166759222045⟩ : LGF)) (composeStep_sqrt_of (j := 472) (len := 2772) (nInv :=
    1) lg00LowRad_472 (by decide +kernel)) lg00LowSv_472

theorem lg00LowCv_i473_0 :
    coverOk (lg00Cert.cfgLow.forWitness 2 1) [2] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
