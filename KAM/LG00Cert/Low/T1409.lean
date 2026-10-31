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
public import KAM.LG00Cert.Low.T1403
public import KAM.LG00Cert.Low.T1408
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1409 (generated)

Pieces: Xwv876 (decide), Xw876 (radius), Sv876 (decide), S876 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_876 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      14)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [3, -3])) ⟨lg00CharP14, 8, 60⟩ (fun j => [(⟨1422756662009510054640261257⟩ : LGF),
      (⟨1427334983864342485764054719⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨2886289715598452626871786713⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_876 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [3, -3]) = some (⟨2886289715598452626871786713⟩ : LGF) :=
  charWitRadius_eq (c := 14) (E := ⟨lg00CharP14, 8, 60⟩) (rs := (fun j =>
    [(⟨1422756662009510054640261257⟩ : LGF), (⟨1427334983864342485764054719⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_876_0
    lg00LowRes_876_1) lg00LowRadv_876

theorem lg00LowSv_876 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 876 (.char [3, -3]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [3, -3] (⟨2886289715598452626871786713⟩
      : LGF) (⟨2886289715598452626871786713⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_876 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 876 = true :=
  segOk_of_oneSegOk (op := .char [3, -3]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [3, -3] (⟨2886289715598452626871786713⟩ : LGF)
    (⟨2886289715598452626871786713⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_876) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_876

end KAM.LG00Cert
