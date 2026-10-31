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
public import KAM.LG00Cert.Low.T905
public import KAM.LG00Cert.Low.T910
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 911 (generated)

Pieces: Xwv503 (decide), Xw503 (radius), Sv503 (decide), S503 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_503 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      6)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [1,
      1])) ⟨lg00CharP6, 8, 60⟩ (fun j => [(⟨1804158245437790195581495079⟩ : LGF),
      (⟨1802719869007120671786070270⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨2587927693257942825186735609⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_503 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, 1]) = some (⟨2587927693257942825186735609⟩ : LGF) :=
  charWitRadius_eq (c := 6) (E := ⟨lg00CharP6, 8, 60⟩) (rs := (fun j =>
    [(⟨1804158245437790195581495079⟩ : LGF), (⟨1802719869007120671786070270⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_503_0
    lg00LowRes_503_1) lg00LowRadv_503

theorem lg00LowSv_503 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 503 (.char [1, 1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [1, 1] (⟨2587927693257942825186735609⟩
      : LGF) (⟨2587927693257942825186735609⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_503 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 503 = true :=
  segOk_of_oneSegOk (op := .char [1, 1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [1, 1] (⟨2587927693257942825186735609⟩ : LGF)
    (⟨2587927693257942825186735609⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_503) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_503

end KAM.LG00Cert
