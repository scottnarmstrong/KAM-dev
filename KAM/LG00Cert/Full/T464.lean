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
public import KAM.LG00Cert.Full.T458
public import KAM.LG00Cert.Full.T463
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 464 (generated)

Pieces: Xwv302 (decide), Xw302 (radius), Sv302 (decide), S302 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_302 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 23)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [6, 0])) ⟨lg00CharP23, 8, 60⟩ (fun j => [(⟨886505880354622426⟩ : LGF), (⟨1016890003918510213⟩
      : LGF)].getD j (CertArith.ofInt 0)) = some (⟨1417860007541980637⟩ : LGF) := by
  decide +kernel

theorem lg00FullRad_302 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [6, 0]) = some (⟨1417860007541980637⟩ : LGF) :=
  charWitRadius_eq (c := 23) (E := ⟨lg00CharP23, 8, 60⟩) (rs := (fun j => [(⟨886505880354622426⟩ :
    LGF), (⟨1016890003918510213⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_302_0 lg00FullRes_302_1) lg00FullRadv_302

theorem lg00FullSv_302 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 302 (.char [6, 0]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [6, 0] (⟨1417860007541980637⟩ : LGF)
      (⟨1417860007541980637⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_302 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 302 = true :=
  segOk_of_oneSegOk (op := .char [6, 0]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [6, 0] (⟨1417860007541980637⟩ : LGF) (⟨1417860007541980637⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_302)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_302

end KAM.LG00Cert
