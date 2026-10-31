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
public import KAM.LG00Cert.Full.D9
public import KAM.LG00Cert.Full.T302
public import KAM.LG00Cert.Full.T303
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 304 (generated)

Pieces: Cp209_0_6 (chunk), Cp209_0_7 (chunk), Hp209_0 (head), Rp209_0 (part), Cvp209_1 (decide),
  Gp209_1_0 (group), Rp209_1 (part), Cvp209_2 (decide), Gp209_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p209_0_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1729] 0 106 9000 lg00FullCh_p209_0_6 = true := by
  decide +kernel

theorem lg00FullCk_p209_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1729] 0 106 10500 lg00FullCh_p209_0_7 = true := by
  decide +kernel

theorem lg00FullHd_p209_0 :
    partHeadOk lg00Cert.cfgFull [0, 1729]
      ((lg00CkptFull.slotPair lg00Cert.weight 1650).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1725).1.poly)
      0 128 106 0 (chunksLen [lg00FullCh_p209_0_0, lg00FullCh_p209_0_1, lg00FullCh_p209_0_2,
        lg00FullCh_p209_0_3, lg00FullCh_p209_0_4, lg00FullCh_p209_0_5, lg00FullCh_p209_0_6,
        lg00FullCh_p209_0_7]) = true := by
  decide +kernel

theorem lg00FullPrt_p209_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1729]
      ((lg00CkptFull.slotPair lg00Cert.weight 1650).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1725).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 106 [lg00FullCh_p209_0_0, lg00FullCh_p209_0_1,
        lg00FullCh_p209_0_2, lg00FullCh_p209_0_3, lg00FullCh_p209_0_4, lg00FullCh_p209_0_5,
        lg00FullCh_p209_0_6, lg00FullCh_p209_0_7]) :=
  realPart_of_chunks lg00FullHd_p209_0 (ChunksOk.cons lg00FullCk_p209_0_0 (ChunksOk.cons
    lg00FullCk_p209_0_1 (ChunksOk.cons lg00FullCk_p209_0_2 (ChunksOk.cons lg00FullCk_p209_0_3
    (ChunksOk.cons lg00FullCk_p209_0_4 (ChunksOk.cons lg00FullCk_p209_0_5 (ChunksOk.cons
    lg00FullCk_p209_0_6 (ChunksOk.cons lg00FullCk_p209_0_7 ChunksOk.nil))))))))

theorem lg00FullCv_p209_1 :
    coverOk lg00Cert.cfgFull [0, 1729] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p209_1_0 :
    groupOk lg00Cert.cfgFull [0, 1729]
      ((lg00CkptFull.slotPair lg00Cert.weight 1650).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1725).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p209_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1729]
      ((lg00CkptFull.slotPair lg00Cert.weight 1650).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1725).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p209_2 :
    coverOk lg00Cert.cfgFull [0, 1729] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p209_2_0 :
    groupOk lg00Cert.cfgFull [0, 1729]
      ((lg00CkptFull.slotPair lg00Cert.weight 1650).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1725).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
