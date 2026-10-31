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
public import KAM.LG00Cert.Low.T932
public import KAM.LG00Cert.Low.T937
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 938 (generated)

Pieces: Xwv522 (decide), Xw522 (radius), Sv522 (decide), S522 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_522 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      4)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      -3])) ⟨lg00CharP4, 8, 60⟩ (fun j => [(⟨1439537082123839660913273436⟩ : LGF),
      (⟨1466108223475312544074739478⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨3241043742678009638482750168⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_522 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, -3]) = some (⟨3241043742678009638482750168⟩ : LGF) :=
  charWitRadius_eq (c := 4) (E := ⟨lg00CharP4, 8, 60⟩) (rs := (fun j =>
    [(⟨1439537082123839660913273436⟩ : LGF), (⟨1466108223475312544074739478⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_522_0
    lg00LowRes_522_1) lg00LowRadv_522

theorem lg00LowSv_522 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 522 (.char [1, -3]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [1, -3] (⟨3241043742678009638482750168⟩
      : LGF) (⟨3241043742678009638482750168⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_522 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 522 = true :=
  segOk_of_oneSegOk (op := .char [1, -3]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [1, -3] (⟨3241043742678009638482750168⟩ : LGF)
    (⟨3241043742678009638482750168⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_522) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_522

end KAM.LG00Cert
