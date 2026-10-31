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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import KAM.LG00Cert.Low.Ckpt
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 697 (generated)

Pieces: Rp417_0 (part), Cvp417_1 (decide), Gp417_1_0 (group), Rp417_1 (part), Cvp417_2 (decide),
  Gp417_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p417_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2439]
      ((lg00CkptLow.slotPair lg00Cert.weight 1778).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2415).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p417_1 :
    coverOk lg00Cert.cfgLow [0, 2439] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p417_1_0 :
    groupOk lg00Cert.cfgLow [0, 2439]
      ((lg00CkptLow.slotPair lg00Cert.weight 1778).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2415).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p417_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2439]
      ((lg00CkptLow.slotPair lg00Cert.weight 1778).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2415).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p417_2 :
    coverOk lg00Cert.cfgLow [0, 2439] 2 [[0], [1]] = true := by
  decide +kernel

theorem lg00LowPg_p417_2_0 :
    groupOk lg00Cert.cfgLow [0, 2439]
      ((lg00CkptLow.slotPair lg00Cert.weight 1778).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2415).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
