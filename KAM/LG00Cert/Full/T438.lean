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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 438 (generated)

Pieces: Cp289_0_2 (chunk), Cp289_0_3 (chunk), Cp289_0_4 (chunk), Cp289_0_5 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p289_0_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2585] 0 100 3000 lg00FullCh_p289_0_2 = true := by
  decide +kernel

theorem lg00FullCk_p289_0_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2585] 0 100 4500 lg00FullCh_p289_0_3 = true := by
  decide +kernel

theorem lg00FullCk_p289_0_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2585] 0 100 6000 lg00FullCh_p289_0_4 = true := by
  decide +kernel

theorem lg00FullCk_p289_0_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2585] 0 100 7500 lg00FullCh_p289_0_5 = true := by
  decide +kernel

end KAM.LG00Cert
