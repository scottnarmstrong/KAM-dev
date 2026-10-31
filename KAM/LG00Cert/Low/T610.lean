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
public import KAM.LG00Cert.Low.T604
public import KAM.LG00Cert.Low.T609
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 610 (generated)

Pieces: Xwv363 (decide), Xw363 (radius), Sv363 (decide), S363 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_363 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      18)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [4, -2])) ⟨lg00CharP18, 8, 60⟩ (fun j => [(⟨2170884536110087456954330775⟩ : LGF),
      (⟨2173182010999833286160059693⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨3250837290257584326855902258⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_363 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [4, -2]) = some (⟨3250837290257584326855902258⟩ : LGF) :=
  charWitRadius_eq (c := 18) (E := ⟨lg00CharP18, 8, 60⟩) (rs := (fun j =>
    [(⟨2170884536110087456954330775⟩ : LGF), (⟨2173182010999833286160059693⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_363_0
    lg00LowRes_363_1) lg00LowRadv_363

theorem lg00LowSv_363 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 363 (.char [4, -2]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [4, -2] (⟨3250837290257584326855902258⟩
      : LGF) (⟨3250837290257584326855902258⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_363 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 363 = true :=
  segOk_of_oneSegOk (op := .char [4, -2]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [4, -2] (⟨3250837290257584326855902258⟩ : LGF)
    (⟨3250837290257584326855902258⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_363) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_363

end KAM.LG00Cert
