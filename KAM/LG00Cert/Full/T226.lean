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
public import KAM.LG00Cert.Full.D4
public import KAM.LG00Cert.Full.T225
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 226 (generated)

Pieces: Cp74_2_2 (chunk), Cp74_2_3 (chunk), Cp74_2_4 (chunk), Cp74_2_5 (chunk), Hp74_2 (head),
  Rp74_2 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p74_2_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 381] 2 93 3000 lg00FullCh_p74_2_2 = true := by
  decide +kernel

theorem lg00FullCk_p74_2_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 381] 2 93 4500 lg00FullCh_p74_2_3 = true := by
  decide +kernel

theorem lg00FullCk_p74_2_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 381] 2 93 6000 lg00FullCh_p74_2_4 = true := by
  decide +kernel

theorem lg00FullCk_p74_2_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 381] 2 93 7500 lg00FullCh_p74_2_5 = true := by
  decide +kernel

theorem lg00FullHd_p74_2 :
    partHeadOk lg00Cert.cfgFull [0, 381]
      ((lg00CkptFull.slotPair lg00Cert.weight 344).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 376).1.poly)
      2 128 93 8500 (chunksLen [lg00FullCh_p74_2_0, lg00FullCh_p74_2_1, lg00FullCh_p74_2_2,
        lg00FullCh_p74_2_3, lg00FullCh_p74_2_4, lg00FullCh_p74_2_5]) = true := by
  decide +kernel

theorem lg00FullPrt_p74_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 381]
      ((lg00CkptFull.slotPair lg00Cert.weight 344).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 376).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 93 [lg00FullCh_p74_2_0, lg00FullCh_p74_2_1,
        lg00FullCh_p74_2_2, lg00FullCh_p74_2_3, lg00FullCh_p74_2_4, lg00FullCh_p74_2_5]) :=
  realPart_of_chunks lg00FullHd_p74_2 (ChunksOk.cons lg00FullCk_p74_2_0 (ChunksOk.cons
    lg00FullCk_p74_2_1 (ChunksOk.cons lg00FullCk_p74_2_2 (ChunksOk.cons lg00FullCk_p74_2_3
    (ChunksOk.cons lg00FullCk_p74_2_4 (ChunksOk.cons lg00FullCk_p74_2_5 ChunksOk.nil))))))

end KAM.LG00Cert
