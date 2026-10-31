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
public import KAM.LG00Cert.Low.T107
public import KAM.LG00Cert.Low.T112
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 113 (generated)

Pieces: Xwv61 (decide), Xw61 (radius), Sv61 (decide), S61 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_61 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      2)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [0,
      6])) ⟨lg00CharP2, 8, 60⟩ (fun j => [(⟨1762047932358702063756314189⟩ : LGF),
      (⟨1539826422361095162043957893⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨9240202609694212510024877293⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_61 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [0, 6]) = some (⟨9240202609694212510024877293⟩ : LGF) :=
  charWitRadius_eq (c := 2) (E := ⟨lg00CharP2, 8, 60⟩) (rs := (fun j =>
    [(⟨1762047932358702063756314189⟩ : LGF), (⟨1539826422361095162043957893⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_61_0
    lg00LowRes_61_1) lg00LowRadv_61

theorem lg00LowSv_61 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 61 (.char [0, 6]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [0, 6] (⟨9240202609694212510024877293⟩
      : LGF) (⟨9240202609694212510024877293⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_61 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 61 = true :=
  segOk_of_oneSegOk (op := .char [0, 6]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [0, 6] (⟨9240202609694212510024877293⟩ : LGF)
    (⟨9240202609694212510024877293⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_61) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_61

end KAM.LG00Cert
