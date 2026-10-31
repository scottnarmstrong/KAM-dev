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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Low.T148
public import KAM.LG00Cert.Low.T153
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 154 (generated)

Pieces: Xwv78 (decide), Xw78 (radius), Sv78 (decide), S78 (segment), S79 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_78 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      11)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [2, 0])) ⟨lg00CharP11, 8, 60⟩ (fun j => [(⟨1438794621478455838581445887⟩ : LGF),
      (⟨1435331543577626942152877999⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨1653964578443626897993731361⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_78 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, 0]) = some (⟨1653964578443626897993731361⟩ : LGF) :=
  charWitRadius_eq (c := 11) (E := ⟨lg00CharP11, 8, 60⟩) (rs := (fun j =>
    [(⟨1438794621478455838581445887⟩ : LGF), (⟨1435331543577626942152877999⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_78_0
    lg00LowRes_78_1) lg00LowRadv_78

theorem lg00LowSv_78 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 78 (.char [2, 0]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [2, 0] (⟨1653964578443626897993731361⟩
      : LGF) (⟨1653964578443626897993731361⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_78 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 78 = true :=
  segOk_of_oneSegOk (op := .char [2, 0]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [2, 0] (⟨1653964578443626897993731361⟩ : LGF)
    (⟨1653964578443626897993731361⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_78) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_78

theorem lg00SegLow_79 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 79 = true := by
  rw [segOk_eq_fast]
  decide +kernel

end KAM.LG00Cert
