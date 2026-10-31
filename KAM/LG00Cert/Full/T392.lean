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
public import KAM.LG00Cert.Full.T386
public import KAM.LG00Cert.Full.T391
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 392 (generated)

Pieces: Xwv265 (decide), Xw265 (radius), Sv265 (decide), S265 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_265 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 20)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [4, 2])) ⟨lg00CharP20, 8, 60⟩ (fun j => [(⟨1140949248296058260⟩ : LGF),
      (⟨1445018521826736791⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨2995588111426895386⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_265 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [4, 2]) = some (⟨2995588111426895386⟩ : LGF) :=
  charWitRadius_eq (c := 20) (E := ⟨lg00CharP20, 8, 60⟩) (rs := (fun j => [(⟨1140949248296058260⟩ :
    LGF), (⟨1445018521826736791⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_265_0 lg00FullRes_265_1) lg00FullRadv_265

theorem lg00FullSv_265 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 265 (.char [4, 2]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [4, 2] (⟨2995588111426895386⟩ : LGF)
      (⟨2995588111426895386⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_265 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 265 = true :=
  segOk_of_oneSegOk (op := .char [4, 2]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [4, 2] (⟨2995588111426895386⟩ : LGF) (⟨2995588111426895386⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_265)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_265

end KAM.LG00Cert
