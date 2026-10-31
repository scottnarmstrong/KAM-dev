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
public import KAM.LG00Cert.Full.T210
public import KAM.LG00Cert.Full.T215
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 216 (generated)

Pieces: Xwv67 (decide), Xw67 (radius), Sv67 (decide), S67 (segment), S68 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_67 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 11)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [2, 0])) ⟨lg00CharP11, 8, 60⟩ (fun j => [(⟨903094542029631867⟩ : LGF), (⟨876964577572923569⟩
      : LGF)].getD j (CertArith.ofInt 0)) = some (⟨1025098281985101538⟩ : LGF) := by
  decide +kernel

theorem lg00FullRad_67 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, 0]) = some (⟨1025098281985101538⟩ : LGF) :=
  charWitRadius_eq (c := 11) (E := ⟨lg00CharP11, 8, 60⟩) (rs := (fun j => [(⟨903094542029631867⟩ :
    LGF), (⟨876964577572923569⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_67_0 lg00FullRes_67_1) lg00FullRadv_67

theorem lg00FullSv_67 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 67 (.char [2, 0]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [2, 0] (⟨1025098281985101538⟩ : LGF)
      (⟨1025098281985101538⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_67 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 67 = true :=
  segOk_of_oneSegOk (op := .char [2, 0]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [2, 0] (⟨1025098281985101538⟩ : LGF) (⟨1025098281985101538⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_67)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_67

theorem lg00SegFull_68 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 68 = true := by
  rw [segOk_eq_fast]
  decide +kernel

end KAM.LG00Cert
