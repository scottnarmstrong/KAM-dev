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
public import KAM.LG00Cert.Low.T1654
public import KAM.LG00Cert.Low.T1659
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1660 (generated)

Pieces: Xwv1061 (decide), Xw1061 (radius), Sv1061 (decide), S1061 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_1061 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      22)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [5, 1])) ⟨lg00CharP22, 8, 60⟩ (fun j => [(⟨1889218671268102591603886113⟩ : LGF),
      (⟨1888094850387768959909507922⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨3508198837960842989315375532⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_1061 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [5, 1]) = some (⟨3508198837960842989315375532⟩ : LGF) :=
  charWitRadius_eq (c := 22) (E := ⟨lg00CharP22, 8, 60⟩) (rs := (fun j =>
    [(⟨1889218671268102591603886113⟩ : LGF), (⟨1888094850387768959909507922⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_1061_0
    lg00LowRes_1061_1) lg00LowRadv_1061

theorem lg00LowSv_1061 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 1061 (.char [5, 1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [5, 1] (⟨3508198837960842989315375532⟩
      : LGF) (⟨3508198837960842989315375532⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_1061 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1061 = true :=
  segOk_of_oneSegOk (op := .char [5, 1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [5, 1] (⟨3508198837960842989315375532⟩ : LGF)
    (⟨3508198837960842989315375532⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_1061) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_1061

end KAM.LG00Cert
