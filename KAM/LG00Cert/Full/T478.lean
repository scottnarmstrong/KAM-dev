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
public import KAM.LG00Cert.Full.D13
public import KAM.LG00Cert.Full.D14
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 478 (generated)

Pieces: Cp310_2_2 (chunk), Cp310_2_3 (chunk), Cp310_2_4 (chunk), Cp310_2_5 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p310_2_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2709] 2 106 3000 lg00FullCh_p310_2_2 = true := by
  decide +kernel

theorem lg00FullCk_p310_2_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2709] 2 106 4500 lg00FullCh_p310_2_3 = true := by
  decide +kernel

theorem lg00FullCk_p310_2_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2709] 2 106 6000 lg00FullCh_p310_2_4 = true := by
  decide +kernel

theorem lg00FullCk_p310_2_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2709] 2 106 7500 lg00FullCh_p310_2_5 = true := by
  decide +kernel

end KAM.LG00Cert
