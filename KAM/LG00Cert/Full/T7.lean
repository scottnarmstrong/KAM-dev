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
public import KAM.LG00Cert.Full.D0
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 7 (generated)

Pieces: S6 (segment), Cvp7_0 (decide), Gp7_0_0 (group), Cp7_0_0 (chunk), Cp7_0_1 (chunk), Cp7_0_2
  (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegFull_6 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 6 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00FullCv_p7_0 :
    coverOk lg00Cert.cfgFull [0, 45] 0 [[0, 1, 2]] = true := by
  decide +kernel

theorem lg00FullPg_p7_0_0 :
    groupOk lg00Cert.cfgFull [0, 45]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 44).1.poly)
      0 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_p7_0_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 45] 0 101 0 lg00FullCh_p7_0_0 = true := by
  decide +kernel

theorem lg00FullCk_p7_0_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 45] 0 101 1500 lg00FullCh_p7_0_1 = true := by
  decide +kernel

theorem lg00FullCk_p7_0_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 45] 0 101 3000 lg00FullCh_p7_0_2 = true := by
  decide +kernel

end KAM.LG00Cert
