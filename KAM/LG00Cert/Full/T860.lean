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
public import KAM.LG00Cert.Full.T854
public import KAM.LG00Cert.Full.T859
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 860 (generated)

Pieces: Xwv539 (decide), Xw539 (radius), Sv539 (decide), S539 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullRadv_539 :
    expWitnessRadiusR 2 lg00Cert.weight (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length
      + 14)) (charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc (lg00Cert.emb.normKey 2
      [3, -3])) ⟨lg00CharP14, 8, 60⟩ (fun j => [(⟨1168379169735074456⟩ : LGF),
      (⟨1513478040804510077⟩ : LGF)].getD j (CertArith.ofInt 0)) = some (⟨2716972831460929357⟩ :
      LGF) := by
  decide +kernel

theorem lg00FullRad_539 :
    charWitRadius 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      (lg00Cert.emb.normKey 2 [3, -3]) = some (⟨2716972831460929357⟩ : LGF) :=
  charWitRadius_eq (c := 14) (E := ⟨lg00CharP14, 8, 60⟩) (rs := (fun j => [(⟨1168379169735074456⟩ :
    LGF), (⟨1513478040804510077⟩ : LGF)].getD j (CertArith.ofInt 0))) (findKeyIdx_eq_of
    (by decide +kernel)) (forall_fin2 lg00FullRes_539_0 lg00FullRes_539_1) lg00FullRadv_539

theorem lg00FullSv_539 :
    oneSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight 539 (.char [3, -3]) (charStepR 2
      lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00CkptFull [3, -3] (⟨2716972831460929357⟩ : LGF)
      (⟨2716972831460929357⟩ : LGF)) = true := by
  decide +kernel

theorem lg00SegFull_539 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 539 = true :=
  segOk_of_oneSegOk (op := .char [3, -3]) (F := charStepR 2 lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00CkptFull [3, -3] (⟨2716972831460929357⟩ : LGF) (⟨2716972831460929357⟩ :
    LGF)) (fun s m _ _ => composeStep_char_R (WitRadiusIs.of_radius lg00FullRad_539)
    (WitRadiusIs.of_none (by decide +kernel)) s m) lg00FullSv_539

end KAM.LG00Cert
