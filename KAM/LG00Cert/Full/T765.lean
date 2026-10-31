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
public import KAM.LG00Cert.Full.T759
public import KAM.LG00Cert.Full.T764
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 765 (generated)

Pieces: Xwv476 (decide), Xw476 (radius), Sv476 (decide), S476 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_476 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 15)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [3, -1])) ⟨lg00CharP15, 8, 60⟩ (fun j => [(⟨1191082579551290492⟩ : LGF),
      (⟨1426156536882389183⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨1573997938752728943⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_476 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [3, -1]) = some (⟨1573997938752728943⟩ : LGF) :=
  charWitRadius_eq (c := 15) (E := ⟨lg00CharP15, 8, 60⟩) (rs := (fun j => [(⟨1191082579551290492⟩ :
    LGF), (⟨1426156536882389183⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_476_0 lg00FullRes_476_1) lg00FullRadv_476

theorem lg00FullSv_476 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 476 (.char [3, -1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [3, -1] (⟨1573997938752728943⟩ : LGF)
      (⟨1573997938752728943⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_476 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 476 = true :=
  segOk_of_oneSegOk (op := .char [3, -1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [3, -1] (⟨1573997938752728943⟩ : LGF) (⟨1573997938752728943⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_476)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_476

end KAM.LG00Cert
