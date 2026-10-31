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
public import KAM.LG00Cert.Full.D26
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1054 (generated)

Pieces: Cp655_2_6 (chunk), Cp655_2_7 (chunk), Cp655_2_8 (chunk), Cp655_2_9 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p655_2_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7231] 2 137 9000 lg00FullCh_p655_2_6 = true := by
  decide +kernel

theorem lg00FullCk_p655_2_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7231] 2 137 10500 lg00FullCh_p655_2_7 = true := by
  decide +kernel

theorem lg00FullCk_p655_2_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7231] 2 137 12000 lg00FullCh_p655_2_8 = true := by
  decide +kernel

theorem lg00FullCk_p655_2_9 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7231] 2 137 13500 lg00FullCh_p655_2_9 = true := by
  decide +kernel

end KAM.LG00Cert
