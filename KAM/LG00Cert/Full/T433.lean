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
public import KAM.LG00Cert.Full.D12
public import KAM.LG00Cert.Full.T432
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 433 (generated)

Pieces: Cp286_0_3 (chunk), Cp286_0_4 (chunk), Cp286_0_5 (chunk), Hp286_0 (head), Rp286_0 (part),
  Cvp286_1 (decide), Gp286_1_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p286_0_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2578] 0 90 4500 lg00FullCh_p286_0_3 = true := by
  decide +kernel

theorem lg00FullCk_p286_0_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2578] 0 90 6000 lg00FullCh_p286_0_4 = true := by
  decide +kernel

theorem lg00FullCk_p286_0_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2578] 0 90 7500 lg00FullCh_p286_0_5 = true := by
  decide +kernel

theorem lg00FullHd_p286_0 :
    partHeadOk lg00Cert.cfgFull [0, 2578]
      ((lg00CkptFull.slotPair lg00Cert.weight 2576).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2574).1.poly)
      0 128 90 0 (chunksLen [lg00FullCh_p286_0_0, lg00FullCh_p286_0_1, lg00FullCh_p286_0_2,
        lg00FullCh_p286_0_3, lg00FullCh_p286_0_4, lg00FullCh_p286_0_5]) = true := by
  decide +kernel

theorem lg00FullPrt_p286_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2578]
      ((lg00CkptFull.slotPair lg00Cert.weight 2576).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2574).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 90 [lg00FullCh_p286_0_0, lg00FullCh_p286_0_1,
        lg00FullCh_p286_0_2, lg00FullCh_p286_0_3, lg00FullCh_p286_0_4, lg00FullCh_p286_0_5]) :=
  realPart_of_chunks lg00FullHd_p286_0 (ChunksOk.cons lg00FullCk_p286_0_0 (ChunksOk.cons
    lg00FullCk_p286_0_1 (ChunksOk.cons lg00FullCk_p286_0_2 (ChunksOk.cons lg00FullCk_p286_0_3
    (ChunksOk.cons lg00FullCk_p286_0_4 (ChunksOk.cons lg00FullCk_p286_0_5 ChunksOk.nil))))))

theorem lg00FullCv_p286_1 :
    coverOk lg00Cert.cfgFull [0, 2578] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p286_1_0 :
    groupOk lg00Cert.cfgFull [0, 2578]
      ((lg00CkptFull.slotPair lg00Cert.weight 2576).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2574).1.poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert
