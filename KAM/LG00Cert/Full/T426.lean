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
public import KAM.LG00Cert.Full.T424
public import KAM.LG00Cert.Full.T425
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 426 (generated)

Pieces: Cp281_0_7 (chunk), Cp281_0_8 (chunk), Hp281_0 (head), Rp281_0 (part), Cvp281_1 (decide),
  Gp281_1_0 (group), Rp281_1 (part), Cvp281_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p281_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2432] 0 115 10500 lg00FullCh_p281_0_7 = true := by
  decide +kernel

theorem lg00FullCk_p281_0_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2432] 0 115 12000 lg00FullCh_p281_0_8 = true := by
  decide +kernel

theorem lg00FullHd_p281_0 :
    partHeadOk lg00Cert.cfgFull [0, 2432]
      ((lg00CkptFull.slotPair lg00Cert.weight 1779).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2413).1.poly)
      0 128 115 13125 (chunksLen [lg00FullCh_p281_0_0, lg00FullCh_p281_0_1, lg00FullCh_p281_0_2,
        lg00FullCh_p281_0_3, lg00FullCh_p281_0_4, lg00FullCh_p281_0_5, lg00FullCh_p281_0_6,
        lg00FullCh_p281_0_7, lg00FullCh_p281_0_8]) = true := by
  decide +kernel

theorem lg00FullPrt_p281_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2432]
      ((lg00CkptFull.slotPair lg00Cert.weight 1779).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2413).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 115 [lg00FullCh_p281_0_0, lg00FullCh_p281_0_1,
        lg00FullCh_p281_0_2, lg00FullCh_p281_0_3, lg00FullCh_p281_0_4, lg00FullCh_p281_0_5,
        lg00FullCh_p281_0_6, lg00FullCh_p281_0_7, lg00FullCh_p281_0_8]) :=
  realPart_of_chunks lg00FullHd_p281_0 (ChunksOk.cons lg00FullCk_p281_0_0 (ChunksOk.cons
    lg00FullCk_p281_0_1 (ChunksOk.cons lg00FullCk_p281_0_2 (ChunksOk.cons lg00FullCk_p281_0_3
    (ChunksOk.cons lg00FullCk_p281_0_4 (ChunksOk.cons lg00FullCk_p281_0_5 (ChunksOk.cons
    lg00FullCk_p281_0_6 (ChunksOk.cons lg00FullCk_p281_0_7 (ChunksOk.cons lg00FullCk_p281_0_8
    ChunksOk.nil)))))))))

theorem lg00FullCv_p281_1 :
    coverOk lg00Cert.cfgFull [0, 2432] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p281_1_0 :
    groupOk lg00Cert.cfgFull [0, 2432]
      ((lg00CkptFull.slotPair lg00Cert.weight 1779).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2413).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p281_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2432]
      ((lg00CkptFull.slotPair lg00Cert.weight 1779).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2413).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p281_2 :
    coverOk lg00Cert.cfgFull [0, 2432] 2 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
