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
public import KAM.LG00Cert.Low.T1056
public import KAM.LG00Cert.Low.T1061
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1062 (generated)

Pieces: Xwv606 (decide), Xw606 (radius), Sv606 (decide), S606 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_606 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      3)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      -5])) ⟨lg00CharP3, 8, 60⟩ (fun j => [(⟨1329183466182644596266186163⟩ : LGF),
      (⟨1565701079947390095992220344⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨5711005718646296227496073905⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_606 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, -5]) = some (⟨5711005718646296227496073905⟩ : LGF) :=
  charWitRadius_eq (c := 3) (E := ⟨lg00CharP3, 8, 60⟩) (rs := (fun j =>
    [(⟨1329183466182644596266186163⟩ : LGF), (⟨1565701079947390095992220344⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_606_0
    lg00LowRes_606_1) lg00LowRadv_606

theorem lg00LowSv_606 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 606 (.char [1, -5]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [1, -5] (⟨5711005718646296227496073905⟩
      : LGF) (⟨5711005718646296227496073905⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_606 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 606 = true :=
  segOk_of_oneSegOk (op := .char [1, -5]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [1, -5] (⟨5711005718646296227496073905⟩ : LGF)
    (⟨5711005718646296227496073905⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_606) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_606

end KAM.LG00Cert
