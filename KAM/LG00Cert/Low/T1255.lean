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
public import KAM.LG00Cert.Low.T1249
public import KAM.LG00Cert.Low.T1254
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1255 (generated)

Pieces: Xwv757 (decide), Xw757 (radius), Sv757 (decide), S757 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_757 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      15)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [3, -1])) ⟨lg00CharP15, 8, 60⟩ (fun j => [(⟨1759544844138240690646283412⟩ : LGF),
      (⟨2109114003890909805296220898⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨2326340695200934654428232802⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_757 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [3, -1]) = some (⟨2326340695200934654428232802⟩ : LGF) :=
  charWitRadius_eq (c := 15) (E := ⟨lg00CharP15, 8, 60⟩) (rs := (fun j =>
    [(⟨1759544844138240690646283412⟩ : LGF), (⟨2109114003890909805296220898⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_757_0
    lg00LowRes_757_1) lg00LowRadv_757

theorem lg00LowSv_757 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 757 (.char [3, -1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [3, -1] (⟨2326340695200934654428232802⟩
      : LGF) (⟨2326340695200934654428232802⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_757 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 757 = true :=
  segOk_of_oneSegOk (op := .char [3, -1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [3, -1] (⟨2326340695200934654428232802⟩ : LGF)
    (⟨2326340695200934654428232802⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_757) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_757

end KAM.LG00Cert
