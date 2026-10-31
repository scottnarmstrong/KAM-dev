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
public import KAM.LG00Cert.Low.T1143
public import KAM.LG00Cert.Low.T1148
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1149 (generated)

Pieces: Xwv690 (decide), Xw690 (radius), Sv690 (decide), S690 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_690 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      8)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      5])) ⟨lg00CharP8, 8, 60⟩ (fun j => [(⟨1734422199834943429333446907⟩ : LGF),
      (⟨1531466196832430756872073075⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨7330215735006693473388592433⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_690 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, 5]) = some (⟨7330215735006693473388592433⟩ : LGF) :=
  charWitRadius_eq (c := 8) (E := ⟨lg00CharP8, 8, 60⟩) (rs := (fun j =>
    [(⟨1734422199834943429333446907⟩ : LGF), (⟨1531466196832430756872073075⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_690_0
    lg00LowRes_690_1) lg00LowRadv_690

theorem lg00LowSv_690 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 690 (.char [1, 5]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [1, 5] (⟨7330215735006693473388592433⟩
      : LGF) (⟨7330215735006693473388592433⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_690 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 690 = true :=
  segOk_of_oneSegOk (op := .char [1, 5]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [1, 5] (⟨7330215735006693473388592433⟩ : LGF)
    (⟨7330215735006693473388592433⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_690) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_690

end KAM.LG00Cert
