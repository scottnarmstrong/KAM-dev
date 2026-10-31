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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 326 (generated)

Pieces: Cp218_0_3 (chunk), Cp218_0_4 (chunk), Cp218_0_5 (chunk), Cp218_0_6 (chunk), Hp218_0 (head).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p218_0_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1777] 0 100 4500 lg00FullCh_p218_0_3 = true := by
  decide +kernel

theorem lg00FullCk_p218_0_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1777] 0 100 6000 lg00FullCh_p218_0_4 = true := by
  decide +kernel

theorem lg00FullCk_p218_0_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1777] 0 100 7500 lg00FullCh_p218_0_5 = true := by
  decide +kernel

theorem lg00FullCk_p218_0_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1777] 0 100 9000 lg00FullCh_p218_0_6 = true := by
  decide +kernel

theorem lg00FullHd_p218_0 :
    partHeadOk lg00Cert.cfgFull [0, 1777]
      ((lg00CkptFull.slotPair lg00Cert.weight 1763).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1776).1.poly)
      0 128 100 0 (chunksLen [lg00FullCh_p218_0_0, lg00FullCh_p218_0_1, lg00FullCh_p218_0_2,
        lg00FullCh_p218_0_3, lg00FullCh_p218_0_4, lg00FullCh_p218_0_5, lg00FullCh_p218_0_6]) = true
    := by
  decide +kernel

end KAM.LG00Cert
