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
public import KAM.LG00Cert.Low.T336
public import KAM.LG00Cert.Low.T341
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 342 (generated)

Pieces: Xwv185 (decide), Xw185 (radius), Sv185 (decide), S185 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_185 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      9)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2 [2,
      -4])) ⟨lg00CharP9, 8, 60⟩ (fun j => [(⟨2133007649261752648601027888⟩ : LGF),
      (⟨1536152524228511993546444319⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨5114624021518425215516512395⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_185 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [2, -4]) = some (⟨5114624021518425215516512395⟩ : LGF) :=
  charWitRadius_eq (c := 9) (E := ⟨lg00CharP9, 8, 60⟩) (rs := (fun j =>
    [(⟨2133007649261752648601027888⟩ : LGF), (⟨1536152524228511993546444319⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_185_0
    lg00LowRes_185_1) lg00LowRadv_185

theorem lg00LowSv_185 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 185 (.char [2, -4]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [2, -4] (⟨5114624021518425215516512395⟩
      : LGF) (⟨5114624021518425215516512395⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_185 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 185 = true :=
  segOk_of_oneSegOk (op := .char [2, -4]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [2, -4] (⟨5114624021518425215516512395⟩ : LGF)
    (⟨5114624021518425215516512395⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_185) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_185

end KAM.LG00Cert
