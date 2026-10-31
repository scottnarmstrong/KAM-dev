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
public import KAM.LG00Cert.Full.T548
public import KAM.LG00Cert.Full.T553
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 554 (generated)

Pieces: Xwv338 (decide), Xw338 (radius), Sv338 (decide), S338 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_338 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 6)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [1, 1])) ⟨lg00CharP6, 8, 60⟩ (fun j => [(⟨953483671533296734⟩ : LGF), (⟨1249018412455411168⟩
      : LGF)].getD j (CertArith.ofInt 0)) = some (⟨1580383533887049287⟩ : LGF) := by
  decide +kernel

theorem lg00FullRad_338 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [1, 1]) = some (⟨1580383533887049287⟩ : LGF) :=
  charWitRadius_eq (c := 6) (E := ⟨lg00CharP6, 8, 60⟩) (rs := (fun j => [(⟨953483671533296734⟩ :
    LGF), (⟨1249018412455411168⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_338_0 lg00FullRes_338_1) lg00FullRadv_338

theorem lg00FullSv_338 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 338 (.char [1, 1]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [1, 1] (⟨1580383533887049287⟩ : LGF)
      (⟨1580383533887049287⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_338 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 338 = true :=
  segOk_of_oneSegOk (op := .char [1, 1]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [1, 1] (⟨1580383533887049287⟩ : LGF) (⟨1580383533887049287⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_338)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_338

end KAM.LG00Cert
