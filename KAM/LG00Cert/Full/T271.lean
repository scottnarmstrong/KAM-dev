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
public import KAM.LG00Cert.Full.T265
public import KAM.LG00Cert.Full.T270
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 271 (generated)

Pieces: Xwv102 (decide), Xw102 (radius), Sv102 (decide), S102 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_102 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 12)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [2, 2])) ⟨lg00CharP12, 8, 60⟩ (fun j => [(⟨1108552365105089619⟩ : LGF),
      (⟨1602942116972855892⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨2761122104208877277⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_102 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, 2]) = some (⟨2761122104208877277⟩ : LGF) :=
  charWitRadius_eq (c := 12) (E := ⟨lg00CharP12, 8, 60⟩) (rs := (fun j => [(⟨1108552365105089619⟩ :
    LGF), (⟨1602942116972855892⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_102_0 lg00FullRes_102_1) lg00FullRadv_102

theorem lg00FullSv_102 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 102 (.char [2, 2]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [2, 2] (⟨2761122104208877277⟩ : LGF)
      (⟨2761122104208877277⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_102 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 102 = true :=
  segOk_of_oneSegOk (op := .char [2, 2]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [2, 2] (⟨2761122104208877277⟩ : LGF) (⟨2761122104208877277⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_102)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_102

end KAM.LG00Cert
