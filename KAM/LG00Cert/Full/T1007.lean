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
public import KAM.LG00Cert.Full.T1001
public import KAM.LG00Cert.Full.T1006
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1007 (generated)

Pieces: Xwv634 (decide), Xw634 (radius), Sv634 (decide), S634 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_634 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 22)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [5, 1])) ⟨lg00CharP22, 8, 60⟩ (fun j => [(⟨1103430996882762861⟩ : LGF),
      (⟨1410786067683150688⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨2336428786385345059⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_634 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [5, 1]) = some (⟨2336428786385345059⟩ : LGF) :=
  charWitRadius_eq (c := 22) (E := ⟨lg00CharP22, 8, 60⟩) (rs := (fun j => [(⟨1103430996882762861⟩ :
    LGF), (⟨1410786067683150688⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_634_0 lg00FullRes_634_1) lg00FullRadv_634

theorem lg00FullSv_634 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 634 (.char [5, 1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [5, 1] (⟨2336428786385345059⟩ : LGF)
      (⟨2336428786385345059⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_634 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 634 = true :=
  segOk_of_oneSegOk (op := .char [5, 1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [5, 1] (⟨2336428786385345059⟩ : LGF) (⟨2336428786385345059⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_634)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_634

end KAM.LG00Cert
