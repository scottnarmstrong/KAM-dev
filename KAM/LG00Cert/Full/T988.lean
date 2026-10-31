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
public import KAM.LG00Cert.Full.T982
public import KAM.LG00Cert.Full.T987
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 988 (generated)

Pieces: Xwv624 (decide), Xw624 (radius), Sv624 (decide), S624 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_624 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 21)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [5, -1])) ⟨lg00CharP21, 8, 60⟩ (fun j => [(⟨1203370615554925432⟩ : LGF),
      (⟨1473314915906335942⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨1610154821309204655⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_624 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [5, -1]) = some (⟨1610154821309204655⟩ : LGF) :=
  charWitRadius_eq (c := 21) (E := ⟨lg00CharP21, 8, 60⟩) (rs := (fun j => [(⟨1203370615554925432⟩ :
    LGF), (⟨1473314915906335942⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_624_0 lg00FullRes_624_1) lg00FullRadv_624

theorem lg00FullSv_624 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 624 (.char [5, -1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [5, -1] (⟨1610154821309204655⟩ : LGF)
      (⟨1610154821309204655⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_624 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 624 = true :=
  segOk_of_oneSegOk (op := .char [5, -1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [5, -1] (⟨1610154821309204655⟩ : LGF) (⟨1610154821309204655⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_624)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_624

end KAM.LG00Cert
