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
public import KAM.LG00Cert.Full.T90
public import KAM.LG00Cert.Full.T95
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 96 (generated)

Pieces: Xwv53 (decide), Xw53 (radius), Sv53 (decide), S53 (segment), S54 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_53 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 2)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [0, 6])) ⟨lg00CharP2, 8, 60⟩ (fun j => [(⟨1331395873738936474⟩ : LGF), (⟨1668215197896295407⟩
      : LGF)].getD j (CertArith.ofInt 0)) = some (⟨8399282861357983934⟩ : LGF) := by
  decide +kernel

theorem lg00FullRad_53 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [0, 6]) = some (⟨8399282861357983934⟩ : LGF) :=
  charWitRadius_eq (c := 2) (E := ⟨lg00CharP2, 8, 60⟩) (rs := (fun j => [(⟨1331395873738936474⟩ :
    LGF), (⟨1668215197896295407⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_53_0 lg00FullRes_53_1) lg00FullRadv_53

theorem lg00FullSv_53 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 53 (.char [0, 6]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [0, 6] (⟨8399282861357983934⟩ : LGF)
      (⟨8399282861357983934⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_53 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 53 = true :=
  segOk_of_oneSegOk (op := .char [0, 6]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [0, 6] (⟨8399282861357983934⟩ : LGF) (⟨8399282861357983934⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_53)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_53

theorem lg00SegFull_54 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 54 = true := by
  rw [segOk_eq_fast]
  decide +kernel

end KAM.LG00Cert
