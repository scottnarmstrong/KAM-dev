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
public import KAM.LG00Cert.Low.T41
public import KAM.LG00Cert.Low.T46
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 47 (generated)

Pieces: Xwv24 (decide), Xw24 (radius), Sv24 (decide), S24 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_24 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      1)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [0,
      4])) ⟨lg00CharP1, 8, 60⟩ (fun j => [(⟨1609043507286938652625527817⟩ : LGF),
      (⟨1633249245991165660927569832⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨5130099650817843592636764302⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_24 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [0, 4]) = some (⟨5130099650817843592636764302⟩ : LGF) :=
  charWitRadius_eq (c := 1) (E := ⟨lg00CharP1, 8, 60⟩) (rs := (fun j =>
    [(⟨1609043507286938652625527817⟩ : LGF), (⟨1633249245991165660927569832⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_24_0
    lg00LowRes_24_1) lg00LowRadv_24

theorem lg00LowSv_24 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 24 (.char [0, 4]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [0, 4] (⟨5130099650817843592636764302⟩
      : LGF) (⟨5130099650817843592636764302⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_24 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 24 = true :=
  segOk_of_oneSegOk (op := .char [0, 4]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [0, 4] (⟨5130099650817843592636764302⟩ : LGF)
    (⟨5130099650817843592636764302⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_24) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_24

end KAM.LG00Cert
