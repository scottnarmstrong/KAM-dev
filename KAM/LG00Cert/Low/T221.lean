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
public import KAM.LG00Cert.Low.T215
public import KAM.LG00Cert.Low.T220
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 221 (generated)

Pieces: Xwv124 (decide), Xw124 (radius), Sv124 (decide), S124 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_124 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      12)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [2, 2])) ⟨lg00CharP12, 8, 60⟩ (fun j => [(⟨1416687725415048398547909695⟩ : LGF),
      (⟨1446939929768984121920198506⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨2914600704521792129876694442⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_124 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, 2]) = some (⟨2914600704521792129876694442⟩ : LGF) :=
  charWitRadius_eq (c := 12) (E := ⟨lg00CharP12, 8, 60⟩) (rs := (fun j =>
    [(⟨1416687725415048398547909695⟩ : LGF), (⟨1446939929768984121920198506⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_124_0
    lg00LowRes_124_1) lg00LowRadv_124

theorem lg00LowSv_124 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 124 (.char [2, 2]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [2, 2] (⟨2914600704521792129876694442⟩
      : LGF) (⟨2914600704521792129876694442⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_124 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 124 = true :=
  segOk_of_oneSegOk (op := .char [2, 2]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [2, 2] (⟨2914600704521792129876694442⟩ : LGF)
    (⟨2914600704521792129876694442⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_124) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_124

end KAM.LG00Cert
