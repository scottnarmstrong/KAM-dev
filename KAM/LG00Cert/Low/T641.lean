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
public import KAM.LG00Cert.Low.T635
public import KAM.LG00Cert.Low.T640
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 641 (generated)

Pieces: Xwv388 (decide), Xw388 (radius), Sv388 (decide), S388 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_388 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      20)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [4, 2])) ⟨lg00CharP20, 8, 60⟩ (fun j => [(⟨1489320483264173022404032939⟩ : LGF),
      (⟨1298536693968335000543018268⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨3228266612092457165356222574⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_388 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [4, 2]) = some (⟨3228266612092457165356222574⟩ : LGF) :=
  charWitRadius_eq (c := 20) (E := ⟨lg00CharP20, 8, 60⟩) (rs := (fun j =>
    [(⟨1489320483264173022404032939⟩ : LGF), (⟨1298536693968335000543018268⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_388_0
    lg00LowRes_388_1) lg00LowRadv_388

theorem lg00LowSv_388 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 388 (.char [4, 2]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [4, 2] (⟨3228266612092457165356222574⟩
      : LGF) (⟨3228266612092457165356222574⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_388 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 388 = true :=
  segOk_of_oneSegOk (op := .char [4, 2]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [4, 2] (⟨3228266612092457165356222574⟩ : LGF)
    (⟨3228266612092457165356222574⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_388) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_388

end KAM.LG00Cert
