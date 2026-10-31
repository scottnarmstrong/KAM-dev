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
public import KAM.LG00Cert.Low.T767
public import KAM.LG00Cert.Low.T772
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 773 (generated)

Pieces: Xwv449 (decide), Xw449 (radius), Sv449 (decide), S449 (segment), S450 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_449 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      23)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [6, 0])) ⟨lg00CharP23, 8, 60⟩ (fun j => [(⟨1665244661244987798076116818⟩ : LGF),
      (⟨2011111829621360443684860057⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨2738552655361130932111523589⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_449 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [6, 0]) = some (⟨2738552655361130932111523589⟩ : LGF) :=
  charWitRadius_eq (c := 23) (E := ⟨lg00CharP23, 8, 60⟩) (rs := (fun j =>
    [(⟨1665244661244987798076116818⟩ : LGF), (⟨2011111829621360443684860057⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_449_0
    lg00LowRes_449_1) lg00LowRadv_449

theorem lg00LowSv_449 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 449 (.char [6, 0]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [6, 0] (⟨2738552655361130932111523589⟩
      : LGF) (⟨2738552655361130932111523589⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_449 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 449 = true :=
  segOk_of_oneSegOk (op := .char [6, 0]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [6, 0] (⟨2738552655361130932111523589⟩ : LGF)
    (⟨2738552655361130932111523589⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_449) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_449

theorem lg00SegLow_450 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 450 = true := by
  rw [segOk_eq_fast]
  decide +kernel

end KAM.LG00Cert
