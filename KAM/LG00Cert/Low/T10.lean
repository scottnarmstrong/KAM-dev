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
public import KAM.LG00Cert.Low.T4
public import KAM.LG00Cert.Low.T9
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 10 (generated)

Pieces: Xwv1 (decide), Xw1 (radius), Sv1 (decide), S1 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_1 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      0)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [0,
      2])) ⟨lg00CharP0, 8, 60⟩ (fun j => [(⟨2196146322159187060529356505⟩ : LGF),
      (⟨1395903754844861732248439096⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨3213428068954044916451417976⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_1 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [0, 2]) = some (⟨3213428068954044916451417976⟩ : LGF) :=
  charWitRadius_eq (c := 0) (E := ⟨lg00CharP0, 8, 60⟩) (rs := (fun j =>
    [(⟨2196146322159187060529356505⟩ : LGF), (⟨1395903754844861732248439096⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_1_0
    lg00LowRes_1_1) lg00LowRadv_1

theorem lg00LowSv_1 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 1 (.char [0, 2]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [0, 2] (⟨3213428068954044916451417976⟩
      : LGF) (⟨3213428068954044916451417976⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_1 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1 = true :=
  segOk_of_oneSegOk (op := .char [0, 2]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [0, 2] (⟨3213428068954044916451417976⟩ : LGF)
    (⟨3213428068954044916451417976⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_1) (WitRadiusIs.of_none (by decide +kernel)) s m) lg00LowSv_1

end KAM.LG00Cert
