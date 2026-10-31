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
public import KAM.LG00Cert.Full.T530
public import KAM.LG00Cert.Full.T535
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 536 (generated)

Pieces: Xwv329 (decide), Xw329 (radius), Sv329 (decide), S329 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_329 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 5)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [1, -1])) ⟨lg00CharP5, 8, 60⟩ (fun j => [(⟨1265332972732476996⟩ : LGF),
      (⟨1385528746698782773⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨1691329286773187976⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_329 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, -1]) = some (⟨1691329286773187976⟩ : LGF) :=
  charWitRadius_eq (c := 5) (E := ⟨lg00CharP5, 8, 60⟩) (rs := (fun j => [(⟨1265332972732476996⟩ :
    LGF), (⟨1385528746698782773⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_329_0 lg00FullRes_329_1) lg00FullRadv_329

theorem lg00FullSv_329 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 329 (.char [1, -1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [1, -1] (⟨1691329286773187976⟩ : LGF)
      (⟨1691329286773187976⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_329 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 329 = true :=
  segOk_of_oneSegOk (op := .char [1, -1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [1, -1] (⟨1691329286773187976⟩ : LGF) (⟨1691329286773187976⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_329)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_329

end KAM.LG00Cert
