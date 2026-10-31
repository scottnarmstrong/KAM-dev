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
public import KAM.LG00Cert.Low.T1628
public import KAM.LG00Cert.Low.T1633
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1634 (generated)

Pieces: Xwv1042 (decide), Xw1042 (radius), Sv1042 (decide), S1042 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_1042 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      21)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [5, -1])) ⟨lg00CharP21, 8, 60⟩ (fun j => [(⟨2065265409713859052633689135⟩ : LGF),
      (⟨1781810880834776698366602378⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨2312621438232534740571205472⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_1042 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [5, -1]) = some (⟨2312621438232534740571205472⟩ : LGF) :=
  charWitRadius_eq (c := 21) (E := ⟨lg00CharP21, 8, 60⟩) (rs := (fun j =>
    [(⟨2065265409713859052633689135⟩ : LGF), (⟨1781810880834776698366602378⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_1042_0
    lg00LowRes_1042_1) lg00LowRadv_1042

theorem lg00LowSv_1042 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 1042 (.char [5, -1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [5, -1] (⟨2312621438232534740571205472⟩
      : LGF) (⟨2312621438232534740571205472⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_1042 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1042 = true :=
  segOk_of_oneSegOk (op := .char [5, -1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [5, -1] (⟨2312621438232534740571205472⟩ : LGF)
    (⟨2312621438232534740571205472⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_1042) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_1042

end KAM.LG00Cert
