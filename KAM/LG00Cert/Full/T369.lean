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
public import KAM.LG00Cert.Full.T363
public import KAM.LG00Cert.Full.T368
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 369 (generated)

Pieces: Xwv249 (decide), Xw249 (radius), Sv249 (decide), S249 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_249 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 18)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [4, -2])) ⟨lg00CharP18, 8, 60⟩ (fun j => [(⟨1225974035485698374⟩ : LGF),
      (⟨1543759348491120294⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨2074135097386956089⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_249 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [4, -2]) = some (⟨2074135097386956089⟩ : LGF) :=
  charWitRadius_eq (c := 18) (E := ⟨lg00CharP18, 8, 60⟩) (rs := (fun j => [(⟨1225974035485698374⟩ :
    LGF), (⟨1543759348491120294⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_249_0 lg00FullRes_249_1) lg00FullRadv_249

theorem lg00FullSv_249 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 249 (.char [4, -2]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [4, -2] (⟨2074135097386956089⟩ : LGF)
      (⟨2074135097386956089⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_249 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 249 = true :=
  segOk_of_oneSegOk (op := .char [4, -2]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [4, -2] (⟨2074135097386956089⟩ : LGF) (⟨2074135097386956089⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_249)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_249

end KAM.LG00Cert
