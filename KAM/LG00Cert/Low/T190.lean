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
public import KAM.LG00Cert.Low.T184
public import KAM.LG00Cert.Low.T189
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 190 (generated)

Pieces: Xwv100 (decide), Xw100 (radius), Sv100 (decide), S100 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_100 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      10)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [2, -2])) ⟨lg00CharP10, 8, 60⟩ (fun j => [(⟨2044713213828862974490870002⟩ : LGF),
      (⟨1814788062602026755283669967⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨3101069705692715345857495472⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_100 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, -2]) = some (⟨3101069705692715345857495472⟩ : LGF) :=
  charWitRadius_eq (c := 10) (E := ⟨lg00CharP10, 8, 60⟩) (rs := (fun j =>
    [(⟨2044713213828862974490870002⟩ : LGF), (⟨1814788062602026755283669967⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_100_0
    lg00LowRes_100_1) lg00LowRadv_100

theorem lg00LowSv_100 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 100 (.char [2, -2]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [2, -2] (⟨3101069705692715345857495472⟩
      : LGF) (⟨3101069705692715345857495472⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_100 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 100 = true :=
  segOk_of_oneSegOk (op := .char [2, -2]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [2, -2] (⟨3101069705692715345857495472⟩ : LGF)
    (⟨3101069705692715345857495472⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_100) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_100

end KAM.LG00Cert
