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
public import KAM.LG00Cert.Full.D3
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 195 (generated)

Pieces: Cp63_2_0 (chunk), Cp63_2_1 (chunk), Cp63_2_2 (chunk), Cp63_2_3 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p63_2_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 310] 2 116 0 lg00FullCh_p63_2_0 = true := by
  decide +kernel

theorem lg00FullCk_p63_2_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 310] 2 116 1500 lg00FullCh_p63_2_1 = true := by
  decide +kernel

theorem lg00FullCk_p63_2_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 310] 2 116 3000 lg00FullCh_p63_2_2 = true := by
  decide +kernel

theorem lg00FullCk_p63_2_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 310] 2 116 4500 lg00FullCh_p63_2_3 = true := by
  decide +kernel

end KAM.LG00Cert
