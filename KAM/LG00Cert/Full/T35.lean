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
public import KAM.LG00Cert.Full.T29
public import KAM.LG00Cert.Full.T34
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 35 (generated)

Pieces: Xwv21 (decide), Xw21 (radius), Sv21 (decide), S21 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_21 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 1)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [0, 4])) ⟨lg00CharP1, 8, 60⟩ (fun j => [(⟨1232730982102160074⟩ : LGF), (⟨1596755860858527640⟩
      : LGF)].getD j (CertArith.ofInt 0)) = some (⟨4479403324315044135⟩ : LGF) := by
  decide +kernel

theorem lg00FullRad_21 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [0, 4]) = some (⟨4479403324315044135⟩ : LGF) :=
  charWitRadius_eq (c := 1) (E := ⟨lg00CharP1, 8, 60⟩) (rs := (fun j => [(⟨1232730982102160074⟩ :
    LGF), (⟨1596755860858527640⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_21_0 lg00FullRes_21_1) lg00FullRadv_21

theorem lg00FullSv_21 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 21 (.char [0, 4]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [0, 4] (⟨4479403324315044135⟩ : LGF)
      (⟨4479403324315044135⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_21 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 21 = true :=
  segOk_of_oneSegOk (op := .char [0, 4]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [0, 4] (⟨4479403324315044135⟩ : LGF) (⟨4479403324315044135⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_21)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_21

end KAM.LG00Cert
