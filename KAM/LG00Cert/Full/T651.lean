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
public import KAM.LG00Cert.Full.T645
public import KAM.LG00Cert.Full.T650
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 651 (generated)

Pieces: Xwv396 (decide), Xw396 (radius), Sv396 (decide), S396 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_396 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 3)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [1, -5])) ⟨lg00CharP3, 8, 60⟩ (fun j => [(⟨1071224048477330481⟩ : LGF),
      (⟨1364757258686304915⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨4808685095260754784⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_396 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, -5]) = some (⟨4808685095260754784⟩ : LGF) :=
  charWitRadius_eq (c := 3) (E := ⟨lg00CharP3, 8, 60⟩) (rs := (fun j => [(⟨1071224048477330481⟩ :
    LGF), (⟨1364757258686304915⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_396_0 lg00FullRes_396_1) lg00FullRadv_396

theorem lg00FullSv_396 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 396 (.char [1, -5]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [1, -5] (⟨4808685095260754784⟩ : LGF)
      (⟨4808685095260754784⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_396 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 396 = true :=
  segOk_of_oneSegOk (op := .char [1, -5]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [1, -5] (⟨4808685095260754784⟩ : LGF) (⟨4808685095260754784⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_396)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_396

end KAM.LG00Cert
