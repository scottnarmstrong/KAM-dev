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
public import KAM.LG00Cert.Full.D10
public import KAM.LG00Cert.Full.D11
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 366 (generated)

Pieces: Gx249_1_3_2 (group), Cx249_1_3_0 (chunk), Cx249_1_3_1 (chunk), Cx249_1_3_2 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_x249_1_3_2 :
    groupOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) [1, 1]
      (itemsPoly ((charPhaseModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc
        (lg00Cert.emb.normKey 2 [4, -2])).poly.terms.filterMap (derivItem 1)))
      (lg00CharP18.negP)
      3 [2] = true := by
  decide +kernel

theorem lg00FullCk_x249_1_3_0 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) lg00Cert.weight [1,
      1] 3 99 0 lg00FullCh_x249_1_3_0 = true := by
  decide +kernel

theorem lg00FullCk_x249_1_3_1 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) lg00Cert.weight [1,
      1] 3 99 1500 lg00FullCh_x249_1_3_1 = true := by
  decide +kernel

theorem lg00FullCk_x249_1_3_2 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 18)) lg00Cert.weight [1,
      1] 3 99 3000 lg00FullCh_x249_1_3_2 = true := by
  decide +kernel

end KAM.LG00Cert
