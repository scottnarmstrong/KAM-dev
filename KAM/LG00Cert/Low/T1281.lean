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
public import KAM.LG00Cert.Low.T1275
public import KAM.LG00Cert.Low.T1280
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1281 (generated)

Pieces: Xwv776 (decide), Xw776 (radius), Sv776 (decide), S776 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowRadv_776 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length +
      16)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [3, 1])) ⟨lg00CharP16, 8, 60⟩ (fun j => [(⟨1787270468767576977744667226⟩ : LGF),
      (⟨2175148270824999034583526084⟩ : LGF)].getD j (CertArith.ofInt 0)) = some
      (⟨3234595578124525334233807975⟩ : LGF) := by
  decide +kernel

theorem lg00LowRad_776 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [3, 1]) = some (⟨3234595578124525334233807975⟩ : LGF) :=
  charWitRadius_eq (c := 16) (E := ⟨lg00CharP16, 8, 60⟩) (rs := (fun j =>
    [(⟨1787270468767576977744667226⟩ : LGF), (⟨2175148270824999034583526084⟩ : LGF)].getD j
    (CertArith.ofInt 0))) (findKeyIdx_eq_of (by decide +kernel)) (forall_fin2 lg00LowRes_776_0
    lg00LowRes_776_1) lg00LowRadv_776

theorem lg00LowSv_776 :
    oneSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight 776 (.char [3, 1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptLow [3, 1] (⟨3234595578124525334233807975⟩
      : LGF) (⟨3234595578124525334233807975⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegLow_776 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 776 = true :=
  segOk_of_oneSegOk (op := .char [3, 1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptLow [3, 1] (⟨3234595578124525334233807975⟩ : LGF)
    (⟨3234595578124525334233807975⟩ : LGF)) (fun s m _ _ => composeStep_char_R
    (WitRadiusIs.of_radius lg00LowRad_776) (WitRadiusIs.of_none (by decide +kernel)) s m)
    lg00LowSv_776

end KAM.LG00Cert
