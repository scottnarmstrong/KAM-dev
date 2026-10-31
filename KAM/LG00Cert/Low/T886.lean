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
public import KAM.LG00Cert.Low.T880
public import KAM.LG00Cert.Low.T885
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 886 (generated)

Pieces: Xwv487 (decide), Xw487 (radius), Sv487 (decide), S487 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_487 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      5)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      -1])) ⟨lg00CharP5, 8, 60⟩ (fun j => [(⟨2058240113533886860765743493⟩ : LGF),
      (⟨1783222129891742806565853706⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨2448928758224316619627442078⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_487 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, -1]) = some (⟨2448928758224316619627442078⟩ : LGF) :=
  charWitRadius_eq (c := 5) (E := ⟨lg00CharP5, 8, 60⟩) (rs := (fun j =>
    [(⟨2058240113533886860765743493⟩ : LGF), (⟨1783222129891742806565853706⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_487_0
    lg00LowRes_487_1) lg00LowRadv_487

theorem lg00LowSv_487 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 487 (.char [1, -1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [1, -1] (⟨2448928758224316619627442078⟩
      : LGF) (⟨2448928758224316619627442078⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_487 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 487 = true :=
  segOk_of_oneSegOk (op := .char [1, -1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [1, -1] (⟨2448928758224316619627442078⟩ : LGF)
    (⟨2448928758224316619627442078⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_487) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_487

end KAM.LG00Cert
