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
public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Full.T698
public import KAM.LG00Cert.Full.T703
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 704 (generated)

Pieces: Xwv441 (decide), Xw441 (radius), Sv441 (decide), S441 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_441 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 8)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [1, 5])) ⟨lg00CharP8, 8, 60⟩ (fun j => [(⟨1260007411889909568⟩ : LGF), (⟨1542754182143437263⟩
      : LGF)].getD j (CertArith.ofInt 0)) = some (⟨6292162902558236171⟩ : LGF) := by
  decide +kernel

theorem lg00FullRad_441 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, 5]) = some (⟨6292162902558236171⟩ : LGF) :=
  charWitRadius_eq (c := 8) (E := ⟨lg00CharP8, 8, 60⟩) (rs := (fun j => [(⟨1260007411889909568⟩ :
    LGF), (⟨1542754182143437263⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_441_0 lg00FullRes_441_1) lg00FullRadv_441

theorem lg00FullSv_441 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 441 (.char [1, 5]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [1, 5] (⟨6292162902558236171⟩ : LGF)
      (⟨6292162902558236171⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_441 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 441 = true :=
  segOk_of_oneSegOk (op := .char [1, 5]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [1, 5] (⟨6292162902558236171⟩ : LGF) (⟨6292162902558236171⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_441)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_441

end KAM.LG00Cert
