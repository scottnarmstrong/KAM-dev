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
public import KAM.LG00Cert.Low.T510
public import KAM.LG00Cert.Low.T515
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 516 (generated)

Pieces: Xwv294 (decide), Xw294 (radius), Sv294 (decide), S294 (segment), S295 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_294 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      19)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [4, 0])) ⟨lg00CharP19, 8, 60⟩ (fun j => [(⟨1926196619829621019646882640⟩ : LGF),
      (⟨1879540998259500837978236130⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨2491728789804224105871650168⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_294 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [4, 0]) = some (⟨2491728789804224105871650168⟩ : LGF) :=
  charWitRadius_eq (c := 19) (E := ⟨lg00CharP19, 8, 60⟩) (rs := (fun j =>
    [(⟨1926196619829621019646882640⟩ : LGF), (⟨1879540998259500837978236130⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_294_0
    lg00LowRes_294_1) lg00LowRadv_294

theorem lg00LowSv_294 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 294 (.char [4, 0]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [4, 0] (⟨2491728789804224105871650168⟩
      : LGF) (⟨2491728789804224105871650168⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_294 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 294 = true :=
  segOk_of_oneSegOk (op := .char [4, 0]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [4, 0] (⟨2491728789804224105871650168⟩ : LGF)
    (⟨2491728789804224105871650168⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_294) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_294

theorem lg00SegLow_295 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 295 = true := by
  rw [segOk_eq_fast]
  decide +kernel

end KAM.LG00Cert
