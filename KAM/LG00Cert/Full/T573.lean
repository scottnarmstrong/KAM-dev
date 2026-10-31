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
public import KAM.LG00Cert.Full.T567
public import KAM.LG00Cert.Full.T572
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 573 (generated)

Pieces: Xwv349 (decide), Xw349 (radius), Sv349 (decide), S349 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_349 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 4)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [1, -3])) ⟨lg00CharP4, 8, 60⟩ (fun j => [(⟨1054184534004031497⟩ : LGF),
      (⟨1524707025493059502⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨2877771622353267248⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_349 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, -3]) = some (⟨2877771622353267248⟩ : LGF) :=
  charWitRadius_eq (c := 4) (E := ⟨lg00CharP4, 8, 60⟩) (rs := (fun j => [(⟨1054184534004031497⟩ :
    LGF), (⟨1524707025493059502⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_349_0 lg00FullRes_349_1) lg00FullRadv_349

theorem lg00FullSv_349 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 349 (.char [1, -3]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [1, -3] (⟨2877771622353267248⟩ : LGF)
      (⟨2877771622353267248⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_349 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 349 = true :=
  segOk_of_oneSegOk (op := .char [1, -3]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [1, -3] (⟨2877771622353267248⟩ : LGF) (⟨2877771622353267248⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_349)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_349

end KAM.LG00Cert
