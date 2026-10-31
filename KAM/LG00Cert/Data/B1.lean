/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Format
public import KAM.LG00Cert.Data.W0
public import KAM.LG00Cert.Data.W1
public import KAM.LG00Cert.Data.E0
public import KAM.LG00Cert.Data.A0
public import KAM.LG00Cert.Data.A1
public import KAM.LG00Cert.Data.A2
public import KAM.LG00Cert.Data.A3
public import KAM.LG00Cert.Data.A4
public import KAM.LG00Cert.Data.A5
public import KAM.LG00Cert.Data.A6
public import KAM.LG00Cert.Data.A7
public import KAM.LG00Cert.Data.A8
public import KAM.LG00Cert.Data.A9
public import KAM.LG00Cert.Data.A10
public import KAM.LG00Cert.Data.A11
public import KAM.LG00Cert.Data.A12
public import KAM.LG00Cert.Data.A13
public import KAM.LG00Cert.Data.A14
public import KAM.LG00Cert.Data.A15
public import KAM.LG00Cert.Data.A16
public import KAM.LG00Cert.Data.A17
public import KAM.LG00Cert.Data.A18
public import KAM.LG00Cert.Data.A19
public import KAM.LG00Cert.Data.A20
public import KAM.LG00Cert.Data.A21
public import KAM.LG00Cert.Data.A22
public import KAM.LG00Cert.Data.A23
public import KAM.LG00Cert.Data.A24
public import KAM.LG00Cert.Data.A25
public import KAM.LG00Cert.Data.A26
public import KAM.LG00Cert.Data.A27
public import KAM.LG00Cert.Data.A28
public import KAM.LG00Cert.Data.A29
public import KAM.LG00Cert.Data.A30
public import KAM.LG00Cert.Data.A31
public import KAM.LG00Cert.Data.A32
public import KAM.LG00Cert.Data.A33
public import KAM.LG00Cert.Data.A34
public import KAM.LG00Cert.Data.A35
public import KAM.LG00Cert.Data.A36
public import KAM.LG00Cert.Data.A37
public import KAM.LG00Cert.Data.A38
public import KAM.LG00Cert.Data.A39
public import KAM.LG00Cert.Data.A40
public import KAM.LG00Cert.Data.A41
public import KAM.LG00Cert.Data.A42
public import KAM.LG00Cert.Data.A43
public import KAM.LG00Cert.Data.A44
public import KAM.LG00Cert.Data.A45
public import KAM.LG00Cert.Data.A46
public import KAM.LG00Cert.Data.A47
public import KAM.LG00Cert.Data.A48
public import KAM.LG00Cert.Data.A49
public import KAM.LG00Cert.Data.A50
public import KAM.LG00Cert.Data.A51
public import KAM.LG00Cert.Data.A52
public import KAM.LG00Cert.Data.A53
public import KAM.LG00Cert.Data.A54
public import KAM.LG00Cert.Data.A55
public import KAM.LG00Cert.Data.A56
public import KAM.LG00Cert.Data.A57
public import KAM.LG00Cert.Data.A58
public import KAM.LG00Cert.Data.A59
public import KAM.LG00Cert.Data.B0

/-!
# LG00 advice records and books, part 1 (generated)
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

def lg00AdvFull_0_7232_rr : PackedAdvice where
  la := ⟨[-18, -21], [37, 43], [85, 1], 178, 32⟩
  lb := ⟨[-16, -21], [33, 43], [85, 1], 178, 32⟩
  target := ⟨[-16, -21], [33, 43], [85, 1], 178, 32⟩
  scale := 114
  outLog := 104
  rounded :=
    [(lg00AdvFull_0_7232_rr_w0_0 ++ lg00AdvFull_0_7232_rr_w0_1 ++ lg00AdvFull_0_7232_rr_w0_2 ++
      lg00AdvFull_0_7232_rr_w0_3 ++ lg00AdvFull_0_7232_rr_w0_4 ++ lg00AdvFull_0_7232_rr_w0_5 ++
      lg00AdvFull_0_7232_rr_w0_6), (lg00AdvFull_0_7232_rr_w1_0 ++ lg00AdvFull_0_7232_rr_w1_1 ++
      lg00AdvFull_0_7232_rr_w1_2 ++ lg00AdvFull_0_7232_rr_w1_3 ++ lg00AdvFull_0_7232_rr_w1_4 ++
      lg00AdvFull_0_7232_rr_w1_5 ++ lg00AdvFull_0_7232_rr_w1_6), (lg00AdvFull_0_7232_rr_w2_0 ++
      lg00AdvFull_0_7232_rr_w2_1 ++ lg00AdvFull_0_7232_rr_w2_2 ++ lg00AdvFull_0_7232_rr_w2_3 ++
      lg00AdvFull_0_7232_rr_w2_4 ++ lg00AdvFull_0_7232_rr_w2_5 ++ lg00AdvFull_0_7232_rr_w2_6)]

def lg00AdvFull_0_7233_rr : PackedAdvice where
  la := ⟨[-17, -21], [35, 43], [85, 1], 177, 32⟩
  lb := ⟨[-17, -21], [35, 43], [85, 1], 177, 32⟩
  target := ⟨[-16, -21], [33, 43], [85, 1], 177, 32⟩
  scale := 113
  outLog := 107
  rounded :=
    [(lg00AdvFull_0_7233_rr_w0_0 ++ lg00AdvFull_0_7233_rr_w0_1 ++ lg00AdvFull_0_7233_rr_w0_2 ++
      lg00AdvFull_0_7233_rr_w0_3 ++ lg00AdvFull_0_7233_rr_w0_4 ++ lg00AdvFull_0_7233_rr_w0_5 ++
      lg00AdvFull_0_7233_rr_w0_6), (lg00AdvFull_0_7233_rr_w1_0 ++ lg00AdvFull_0_7233_rr_w1_1 ++
      lg00AdvFull_0_7233_rr_w1_2 ++ lg00AdvFull_0_7233_rr_w1_3 ++ lg00AdvFull_0_7233_rr_w1_4 ++
      lg00AdvFull_0_7233_rr_w1_5 ++ lg00AdvFull_0_7233_rr_w1_6), (lg00AdvFull_0_7233_rr_w2_0 ++
      lg00AdvFull_0_7233_rr_w2_1 ++ lg00AdvFull_0_7233_rr_w2_2 ++ lg00AdvFull_0_7233_rr_w2_3 ++
      lg00AdvFull_0_7233_rr_w2_4 ++ lg00AdvFull_0_7233_rr_w2_5 ++ lg00AdvFull_0_7233_rr_w2_6)]

def lg00AdvFull_0_7235_rr : PackedAdvice where
  la := ⟨[-18, -21], [37, 43], [85, 1], 179, 32⟩
  lb := ⟨[-16, -21], [33, 43], [85, 1], 179, 32⟩
  target := ⟨[-17, -21], [35, 43], [85, 1], 179, 32⟩
  scale := 113
  outLog := 106
  rounded :=
    [(lg00AdvFull_0_7235_rr_w0_0 ++ lg00AdvFull_0_7235_rr_w0_1 ++ lg00AdvFull_0_7235_rr_w0_2 ++
      lg00AdvFull_0_7235_rr_w0_3 ++ lg00AdvFull_0_7235_rr_w0_4 ++ lg00AdvFull_0_7235_rr_w0_5 ++
      lg00AdvFull_0_7235_rr_w0_6), (lg00AdvFull_0_7235_rr_w1_0 ++ lg00AdvFull_0_7235_rr_w1_1 ++
      lg00AdvFull_0_7235_rr_w1_2 ++ lg00AdvFull_0_7235_rr_w1_3 ++ lg00AdvFull_0_7235_rr_w1_4 ++
      lg00AdvFull_0_7235_rr_w1_5 ++ lg00AdvFull_0_7235_rr_w1_6), (lg00AdvFull_0_7235_rr_w2_0 ++
      lg00AdvFull_0_7235_rr_w2_1 ++ lg00AdvFull_0_7235_rr_w2_2 ++ lg00AdvFull_0_7235_rr_w2_3 ++
      lg00AdvFull_0_7235_rr_w2_4 ++ lg00AdvFull_0_7235_rr_w2_5 ++ lg00AdvFull_0_7235_rr_w2_6)]

def lg00AdvFull_0_7236_rr : PackedAdvice where
  la := ⟨[-17, -21], [35, 43], [87, 1], 181, 32⟩
  lb := ⟨[-17, -22], [35, 45], [87, 1], 181, 32⟩
  target := ⟨[-17, -22], [35, 45], [87, 1], 181, 32⟩
  scale := 113
  outLog := 107
  rounded :=
    [(lg00AdvFull_0_7236_rr_w0_0 ++ lg00AdvFull_0_7236_rr_w0_1 ++ lg00AdvFull_0_7236_rr_w0_2 ++
      lg00AdvFull_0_7236_rr_w0_3 ++ lg00AdvFull_0_7236_rr_w0_4 ++ lg00AdvFull_0_7236_rr_w0_5 ++
      lg00AdvFull_0_7236_rr_w0_6), (lg00AdvFull_0_7236_rr_w1_0 ++ lg00AdvFull_0_7236_rr_w1_1 ++
      lg00AdvFull_0_7236_rr_w1_2 ++ lg00AdvFull_0_7236_rr_w1_3 ++ lg00AdvFull_0_7236_rr_w1_4 ++
      lg00AdvFull_0_7236_rr_w1_5 ++ lg00AdvFull_0_7236_rr_w1_6), (lg00AdvFull_0_7236_rr_w2_0 ++
      lg00AdvFull_0_7236_rr_w2_1 ++ lg00AdvFull_0_7236_rr_w2_2 ++ lg00AdvFull_0_7236_rr_w2_3 ++
      lg00AdvFull_0_7236_rr_w2_4 ++ lg00AdvFull_0_7236_rr_w2_5 ++ lg00AdvFull_0_7236_rr_w2_6)]

def lg00BookFull_0 : AdviceBook := [
  ([1, 0, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_0_0_ir), ([1, 0, 1],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_0_1_ir), ([0, 45], .packed 96
    lg00AdvFull_0_45_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 46], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvFull_0_46_ri lg00AdvZero), ([0, 66], .packed 96 lg00AdvFull_0_66_rr
    lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 1, 0], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvFull_1_1_0_ir), ([1, 1, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_1_1_ir), ([0, 145], .packed 96 lg00AdvFull_0_145_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 146], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_146_ri lg00AdvZero),
    ([0, 147], .packed 96 lg00AdvFull_0_147_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 179],
    .packed 96 lg00AdvFull_0_179_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 186], .packed 96
    lg00AdvFull_0_186_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 187], .packed 96
    lg00AdvFull_0_187_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 2, 0], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvFull_1_2_0_ir), ([1, 2, 1], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvFull_1_2_1_ir), ([0, 309], .packed 96 lg00AdvFull_0_309_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 310], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_310_ri
    lg00AdvZero), ([0, 311], .packed 96 lg00AdvFull_0_311_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([1, 11, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_11_0_ir), ([1, 11,
    1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_11_1_ir), ([0, 380], .packed
    96 lg00AdvFull_0_380_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 381], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvFull_0_381_ri lg00AdvZero), ([0, 405], .packed 96 lg00AdvFull_0_405_rr
    lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 10, 0], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvFull_1_10_0_ir), ([1, 10, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_10_1_ir), ([1, 12, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_12_0_ir), ([1, 12, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_12_1_ir), ([0, 743], .packed 96 lg00AdvFull_0_743_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 744], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_744_ri lg00AdvZero),
    ([0, 745], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_745_ri lg00AdvZero), ([0, 746],
    .packed 96 lg00AdvFull_0_746_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 747], .packed 96
    lg00AdvFull_0_747_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 842], .packed 96
    lg00AdvFull_0_842_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 849], .packed 96
    lg00AdvFull_0_849_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 851], .packed 96
    lg00AdvFull_0_851_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 9, 0], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvFull_1_9_0_ir), ([1, 9, 1], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvFull_1_9_1_ir), ([1, 13, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_13_0_ir), ([1, 13, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_13_1_ir), ([0, 1500], .packed 96 lg00AdvFull_0_1500_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1501], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_1501_ri
    lg00AdvZero), ([0, 1502], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_1502_ri
    lg00AdvZero), ([0, 1503], .packed 96 lg00AdvFull_0_1503_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1504], .packed 96 lg00AdvFull_0_1504_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1650], .packed 96 lg00AdvFull_0_1650_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 19, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_19_0_ir), ([1, 19, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_19_1_ir), ([0, 1729], .packed 96 lg00AdvFull_0_1729_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1730], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_1730_ri
    lg00AdvZero), ([0, 1731], .packed 96 lg00AdvFull_0_1731_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1763], .packed 96 lg00AdvFull_0_1763_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1777], .packed 96 lg00AdvFull_0_1777_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1778], .packed 96 lg00AdvFull_0_1778_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 18, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_18_0_ir), ([1, 18, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_18_1_ir), ([1, 20, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_20_0_ir), ([1, 20, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_20_1_ir), ([0, 2428], .packed 96 lg00AdvFull_0_2428_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2429], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_2429_ri
    lg00AdvZero), ([0, 2430], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_2430_ri
    lg00AdvZero), ([0, 2431], .packed 96 lg00AdvFull_0_2431_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2432], .packed 96 lg00AdvFull_0_2432_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2578], .packed 96 lg00AdvFull_0_2578_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2585], .packed 96 lg00AdvFull_0_2585_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2586], .packed 96 lg00AdvFull_0_2586_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 23, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_23_0_ir), ([1, 23, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_23_1_ir), ([0, 2708], .packed 96 lg00AdvFull_0_2708_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2709], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_2709_ri
    lg00AdvZero), ([0, 2710], .packed 96 lg00AdvFull_0_2710_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([3, 2745], .packed 96 lg00AdvFull_3_2745_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([2, 0], .packed 96 lg00AdvFull_2_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3,
    2772], .packed 96 lg00AdvFull_3_2772_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([2, 1], .packed
    96 lg00AdvFull_2_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2792], .packed 96
    lg00AdvFull_0_2792_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2793], .packed 96
    lg00AdvFull_0_2793_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2794], .packed 96
    lg00AdvFull_0_2794_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 5, 0], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvFull_1_5_0_ir), ([1, 5, 1], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvFull_1_5_1_ir), ([1, 6, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_6_0_ir), ([1, 6, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_6_1_ir), ([1, 4, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_4_0_ir), ([1, 4, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_4_1_ir), ([1, 7, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_7_0_ir), ([1, 7, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_7_1_ir), ([0, 3617], .packed 96 lg00AdvFull_0_3617_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 3618], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_3618_ri
    lg00AdvZero), ([0, 3619], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_3619_ri
    lg00AdvZero), ([0, 3674], .packed 96 lg00AdvFull_0_3674_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 3, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_3_0_ir),
    ([1, 3, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_3_1_ir), ([1, 8, 0],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_8_0_ir), ([1, 8, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_8_1_ir), ([0, 4482], .packed 96
    lg00AdvFull_0_4482_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 4483], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvFull_0_4483_ri lg00AdvZero), ([0, 4484], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvFull_0_4484_ri lg00AdvZero), ([0, 4485], .packed 96 lg00AdvFull_0_4485_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([1, 15, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_15_0_ir), ([1, 15, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_15_1_ir), ([1, 16, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_16_0_ir), ([1, 16, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_16_1_ir), ([0, 5089], .packed 96 lg00AdvFull_0_5089_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 5090], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_5090_ri
    lg00AdvZero), ([0, 5091], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_5091_ri
    lg00AdvZero), ([0, 5150], .packed 96 lg00AdvFull_0_5150_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 14, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_14_0_ir), ([1, 14, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_14_1_ir), ([1, 17, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_17_0_ir), ([1, 17, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_17_1_ir), ([0, 6228], .packed 96 lg00AdvFull_0_6228_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 6229], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_6229_ri
    lg00AdvZero), ([0, 6230], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_6230_ri
    lg00AdvZero), ([0, 6231], .packed 96 lg00AdvFull_0_6231_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 6232], .packed 96 lg00AdvFull_0_6232_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 6350], .packed 96 lg00AdvFull_0_6350_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 21, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_21_0_ir), ([1, 21, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_21_1_ir), ([1, 22, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_22_0_ir), ([1, 22, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_22_1_ir), ([0, 7158], .packed 96 lg00AdvFull_0_7158_rr lg00AdvZero lg00AdvZero
    lg00AdvZero)]

def lg00BookFull_1 : AdviceBook := [
  ([0, 7159], .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_7159_ri lg00AdvZero), ([0, 7160],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvFull_0_7160_ri lg00AdvZero), ([0, 7161], .packed 96
    lg00AdvFull_0_7161_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7229], .packed 96
    lg00AdvFull_0_7229_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7230], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvFull_0_7230_ri lg00AdvZero), ([0, 7231], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvFull_0_7231_ri lg00AdvZero), ([0, 7232], .packed 96 lg00AdvFull_0_7232_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 7233], .packed 96 lg00AdvFull_0_7233_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 7235], .packed 96 lg00AdvFull_0_7235_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 7236], .packed 96 lg00AdvFull_0_7236_rr lg00AdvZero lg00AdvZero
    lg00AdvZero)]

def lg00AdvLow_3_0_0_0_0_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 205, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 205, 32⟩
  target := ⟨[-13, -15], [27, 31], [41, 1], 205, 32⟩
  scale := 141
  outLog := 139
  rounded :=
    [(lg00AdvLow_3_0_0_0_0_rr_w0_0 ++ lg00AdvLow_3_0_0_0_0_rr_w0_1 ++
      lg00AdvLow_3_0_0_0_0_rr_w0_2)]

def lg00AdvLow_3_0_0_0_1_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 196, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 196, 32⟩
  target := ⟨[-15, -18], [31, 37], [41, 1], 196, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_3_0_0_0_1_rr_w0_0 ++ lg00AdvLow_3_0_0_0_1_rr_w0_1 ++
      lg00AdvLow_3_0_0_0_1_rr_w0_2)]

def lg00AdvLow_3_0_0_0_2_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  target := ⟨[-13, -14], [27, 29], [41, 1], 194, 32⟩
  scale := 141
  outLog := 139
  rounded :=
    [(lg00AdvLow_3_0_0_0_2_ii_w0_0 ++ lg00AdvLow_3_0_0_0_2_ii_w0_1 ++
      lg00AdvLow_3_0_0_0_2_ii_w0_2)]

def lg00AdvLow_3_0_0_0_3_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  target := ⟨[-13, -17], [27, 35], [41, 1], 194, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_3_0_0_0_3_ii_w0_0 ++ lg00AdvLow_3_0_0_0_3_ii_w0_1 ++
      lg00AdvLow_3_0_0_0_3_ii_w0_2)]

def lg00AdvLow_3_0_0_1_0_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 198, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 198, 32⟩
  target := ⟨[-13, -16], [27, 33], [41, 1], 198, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_3_0_0_1_0_rr_w0_0 ++ lg00AdvLow_3_0_0_1_0_rr_w0_1 ++
      lg00AdvLow_3_0_0_1_0_rr_w0_2)]

def lg00AdvLow_3_0_0_1_1_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -18], [31, 37], [41, 1], 201, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_3_0_0_1_1_rr_w0_0 ++ lg00AdvLow_3_0_0_1_1_rr_w0_1 ++
      lg00AdvLow_3_0_0_1_1_rr_w0_2)]

def lg00AdvLow_3_0_0_1_2_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  target := ⟨[-13, -15], [27, 31], [41, 1], 194, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_3_0_0_1_2_ii_w0_0 ++ lg00AdvLow_3_0_0_1_2_ii_w0_1 ++
      lg00AdvLow_3_0_0_1_2_ii_w0_2)]

def lg00AdvLow_3_0_0_1_3_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  target := ⟨[-13, -17], [27, 35], [41, 1], 194, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_3_0_0_1_3_ii_w0_0 ++ lg00AdvLow_3_0_0_1_3_ii_w0_1 ++
      lg00AdvLow_3_0_0_1_3_ii_w0_2)]

def lg00AdvLow_3_0_1_1_0_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 191, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 191, 32⟩
  target := ⟨[-12, -16], [25, 33], [41, 1], 191, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_3_0_1_1_0_rr_w0_0 ++ lg00AdvLow_3_0_1_1_0_rr_w0_1 ++
      lg00AdvLow_3_0_1_1_0_rr_w0_2)]

def lg00AdvLow_3_0_1_1_1_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 205, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 205, 32⟩
  target := ⟨[-15, -19], [31, 39], [41, 1], 205, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_3_0_1_1_1_rr_w0_0 ++ lg00AdvLow_3_0_1_1_1_rr_w0_1 ++
      lg00AdvLow_3_0_1_1_1_rr_w0_2)]

def lg00AdvLow_3_0_1_1_2_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  target := ⟨[-13, -15], [27, 31], [41, 1], 194, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_3_0_1_1_2_ii_w0_0 ++ lg00AdvLow_3_0_1_1_2_ii_w0_1 ++
      lg00AdvLow_3_0_1_1_2_ii_w0_2)]

def lg00AdvLow_3_0_1_1_3_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 194, 32⟩
  target := ⟨[-13, -17], [27, 35], [41, 1], 194, 32⟩
  scale := 141
  outLog := 139
  rounded :=
    [(lg00AdvLow_3_0_1_1_3_ii_w0_0 ++ lg00AdvLow_3_0_1_1_3_ii_w0_1 ++
      lg00AdvLow_3_0_1_1_3_ii_w0_2)]

def lg00AdvLow_3_1_0_0_0_rr : PackedAdvice where
  la := ⟨[-16, -17], [33, 35], [63, 1], 206, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 206, 32⟩
  target := ⟨[-18, -20], [37, 41], [63, 1], 206, 32⟩
  scale := 140
  outLog := 134
  rounded :=
    [(lg00AdvLow_3_1_0_0_0_rr_w0_0 ++ lg00AdvLow_3_1_0_0_0_rr_w0_1 ++ lg00AdvLow_3_1_0_0_0_rr_w0_2
      ++ lg00AdvLow_3_1_0_0_0_rr_w0_3 ++ lg00AdvLow_3_1_0_0_0_rr_w0_4),
      (lg00AdvLow_3_1_0_0_0_rr_w1_0 ++ lg00AdvLow_3_1_0_0_0_rr_w1_1 ++ lg00AdvLow_3_1_0_0_0_rr_w1_2
      ++ lg00AdvLow_3_1_0_0_0_rr_w1_3 ++ lg00AdvLow_3_1_0_0_0_rr_w1_4)]

def lg00AdvLow_3_1_0_0_1_rr : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 196, 32⟩
  lb := ⟨[-12, -14], [25, 29], [63, 1], 196, 32⟩
  target := ⟨[-17, -20], [35, 41], [63, 1], 196, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_3_1_0_0_1_rr_w0_0 ++ lg00AdvLow_3_1_0_0_1_rr_w0_1 ++ lg00AdvLow_3_1_0_0_1_rr_w0_2
      ++ lg00AdvLow_3_1_0_0_1_rr_w0_3 ++ lg00AdvLow_3_1_0_0_1_rr_w0_4)]

def lg00AdvLow_3_1_0_1_0_rr : PackedAdvice where
  la := ⟨[-16, -17], [33, 35], [63, 1], 202, 32⟩
  lb := ⟨[-12, -14], [25, 29], [63, 1], 202, 32⟩
  target := ⟨[-18, -20], [37, 41], [63, 1], 202, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_3_1_0_1_0_rr_w0_0 ++ lg00AdvLow_3_1_0_1_0_rr_w0_1 ++ lg00AdvLow_3_1_0_1_0_rr_w0_2
      ++ lg00AdvLow_3_1_0_1_0_rr_w0_3 ++ lg00AdvLow_3_1_0_1_0_rr_w0_4),
      (lg00AdvLow_3_1_0_1_0_rr_w1_0 ++ lg00AdvLow_3_1_0_1_0_rr_w1_1 ++ lg00AdvLow_3_1_0_1_0_rr_w1_2
      ++ lg00AdvLow_3_1_0_1_0_rr_w1_3 ++ lg00AdvLow_3_1_0_1_0_rr_w1_4)]

def lg00AdvLow_3_1_0_1_1_rr : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 201, 32⟩
  lb := ⟨[-11, -14], [23, 29], [63, 1], 201, 32⟩
  target := ⟨[-18, -21], [37, 43], [63, 1], 201, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_3_1_0_1_1_rr_w0_0 ++ lg00AdvLow_3_1_0_1_1_rr_w0_1 ++ lg00AdvLow_3_1_0_1_1_rr_w0_2
      ++ lg00AdvLow_3_1_0_1_1_rr_w0_3 ++ lg00AdvLow_3_1_0_1_1_rr_w0_4)]

def lg00AdvLow_3_1_1_0_0_rr : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 201, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 201, 32⟩
  target := ⟨[-17, -19], [35, 39], [63, 1], 201, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_3_1_1_0_0_rr_w0_0 ++ lg00AdvLow_3_1_1_0_0_rr_w0_1 ++ lg00AdvLow_3_1_1_0_0_rr_w0_2
      ++ lg00AdvLow_3_1_1_0_0_rr_w0_3 ++ lg00AdvLow_3_1_1_0_0_rr_w0_4)]

def lg00AdvLow_3_1_1_0_1_rr : PackedAdvice where
  la := ⟨[-15, -16], [31, 33], [61, 1], 201, 32⟩
  lb := ⟨[-12, -14], [25, 29], [61, 1], 201, 32⟩
  target := ⟨[-17, -20], [35, 41], [61, 1], 201, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_3_1_1_0_1_rr_w0_0 ++ lg00AdvLow_3_1_1_0_1_rr_w0_1 ++ lg00AdvLow_3_1_1_0_1_rr_w0_2
      ++ lg00AdvLow_3_1_1_0_1_rr_w0_3 ++ lg00AdvLow_3_1_1_0_1_rr_w0_4)]

def lg00AdvLow_3_1_1_1_0_rr : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 196, 32⟩
  lb := ⟨[-12, -14], [25, 29], [63, 1], 196, 32⟩
  target := ⟨[-17, -20], [35, 41], [63, 1], 196, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_3_1_1_1_0_rr_w0_0 ++ lg00AdvLow_3_1_1_1_0_rr_w0_1 ++ lg00AdvLow_3_1_1_1_0_rr_w0_2
      ++ lg00AdvLow_3_1_1_1_0_rr_w0_3 ++ lg00AdvLow_3_1_1_1_0_rr_w0_4)]

def lg00AdvLow_3_1_1_1_1_rr : PackedAdvice where
  la := ⟨[-15, -16], [31, 33], [61, 1], 205, 32⟩
  lb := ⟨[-11, -14], [23, 29], [61, 1], 205, 32⟩
  target := ⟨[-17, -20], [35, 41], [61, 1], 205, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_3_1_1_1_1_rr_w0_0 ++ lg00AdvLow_3_1_1_1_1_rr_w0_1 ++ lg00AdvLow_3_1_1_1_1_rr_w0_2
      ++ lg00AdvLow_3_1_1_1_1_rr_w0_3 ++ lg00AdvLow_3_1_1_1_1_rr_w0_4)]

def lg00AdvLow_1_0_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [23, 29], [49, 1], 202, 32⟩
  target := ⟨[-16, -18], [31, 39], [49, 1], 202, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_0_0_ir_w0_0 ++ lg00AdvLow_1_0_0_ir_w0_1 ++ lg00AdvLow_1_0_0_ir_w0_2 ++
      lg00AdvLow_1_0_0_ir_w0_3)]

def lg00AdvLow_1_0_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [23, 29], [49, 1], 202, 32⟩
  target := ⟨[-16, -19], [32, 40], [49, 1], 202, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_0_1_ir_w0_0 ++ lg00AdvLow_1_0_1_ir_w0_1 ++ lg00AdvLow_1_0_1_ir_w0_2 ++
      lg00AdvLow_1_0_1_ir_w0_3)]

def lg00AdvLow_0_46_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [48, 1], 150, 32⟩
  lb := ⟨[-8, -13], [18, 28], [48, 1], 150, 32⟩
  target := ⟨[0, -2], [1, 5], [48, 1], 150, 32⟩
  scale := 149
  outLog := 111
  rounded :=
    [(lg00AdvLow_0_46_ri_w0_0 ++ lg00AdvLow_0_46_ri_w0_1 ++ lg00AdvLow_0_46_ri_w0_2 ++
      lg00AdvLow_0_46_ri_w0_3)]

def lg00AdvLow_0_48_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [47, 1], 150, 32⟩
  lb := ⟨[-9, -13], [19, 27], [47, 1], 150, 32⟩
  target := ⟨[0, -2], [1, 5], [47, 1], 150, 32⟩
  scale := 149
  outLog := 112
  rounded :=
    [(lg00AdvLow_0_48_rr_w0_0 ++ lg00AdvLow_0_48_rr_w0_1 ++ lg00AdvLow_0_48_rr_w0_2 ++
      lg00AdvLow_0_48_rr_w0_3)]

def lg00AdvLow_0_66_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 184, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 184, 32⟩
  target := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_66_rr_w0_0 ++ lg00AdvLow_0_66_rr_w0_1 ++ lg00AdvLow_0_66_rr_w0_2)]

def lg00AdvLow_1_1_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-18, -18], [34, 41], [50, 1], 203, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_1_0_ir_w0_0 ++ lg00AdvLow_1_1_0_ir_w0_1 ++ lg00AdvLow_1_1_0_ir_w0_2 ++
      lg00AdvLow_1_1_0_ir_w0_3)]

def lg00AdvLow_1_1_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-18, -18], [34, 41], [50, 1], 203, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_1_1_ir_w0_0 ++ lg00AdvLow_1_1_1_ir_w0_1 ++ lg00AdvLow_1_1_1_ir_w0_2 ++
      lg00AdvLow_1_1_1_ir_w0_3)]

def lg00AdvLow_0_146_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 171, 32⟩
  lb := ⟨[-10, -14], [21, 29], [47, 1], 171, 32⟩
  target := ⟨[-5, -8], [11, 17], [47, 1], 171, 32⟩
  scale := 143
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_146_ri_w0_0 ++ lg00AdvLow_0_146_ri_w0_1 ++ lg00AdvLow_0_146_ri_w0_2 ++
      lg00AdvLow_0_146_ri_w0_3)]

def lg00AdvLow_0_147_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 181, 32⟩
  lb := ⟨[-10, -14], [21, 29], [49, 1], 181, 32⟩
  target := ⟨[-7, -11], [15, 23], [49, 1], 181, 32⟩
  scale := 143
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_147_rr_w0_0 ++ lg00AdvLow_0_147_rr_w0_1 ++ lg00AdvLow_0_147_rr_w0_2 ++
      lg00AdvLow_0_147_rr_w0_3)]

def lg00AdvLow_0_148_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 172, 32⟩
  lb := ⟨[-10, -14], [21, 29], [47, 1], 172, 32⟩
  target := ⟨[-5, -9], [11, 19], [47, 1], 172, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_148_rr_w0_0 ++ lg00AdvLow_0_148_rr_w0_1 ++ lg00AdvLow_0_148_rr_w0_2 ++
      lg00AdvLow_0_148_rr_w0_3)]

def lg00AdvLow_0_149_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 175, 32⟩
  lb := ⟨[-10, -14], [21, 29], [49, 1], 175, 32⟩
  target := ⟨[-7, -11], [15, 23], [49, 1], 175, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_149_ri_w0_0 ++ lg00AdvLow_0_149_ri_w0_1 ++ lg00AdvLow_0_149_ri_w0_2 ++
      lg00AdvLow_0_149_ri_w0_3)]

def lg00AdvLow_0_150_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 175, 32⟩
  lb := ⟨[-10, -14], [21, 29], [49, 1], 175, 32⟩
  target := ⟨[-7, -11], [15, 23], [49, 1], 175, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_150_ri_w0_0 ++ lg00AdvLow_0_150_ri_w0_1 ++ lg00AdvLow_0_150_ri_w0_2 ++
      lg00AdvLow_0_150_ri_w0_3)]

def lg00AdvLow_0_179_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 184, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 184, 32⟩
  target := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_179_rr_w0_0 ++ lg00AdvLow_0_179_rr_w0_1 ++ lg00AdvLow_0_179_rr_w0_2)]

def lg00AdvLow_0_186_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [39, 1], 173, 32⟩
  lb := ⟨[-7, -10], [15, 21], [39, 1], 173, 32⟩
  target := ⟨[-5, -6], [11, 13], [39, 1], 173, 32⟩
  scale := 143
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_186_rr_w0_0 ++ lg00AdvLow_0_186_rr_w0_1 ++ lg00AdvLow_0_186_rr_w0_2)]

def lg00AdvLow_0_187_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 177, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 177, 32⟩
  target := ⟨[-6, -7], [13, 15], [41, 1], 177, 32⟩
  scale := 143
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_187_rr_w0_0 ++ lg00AdvLow_0_187_rr_w0_1 ++ lg00AdvLow_0_187_rr_w0_2)]

def lg00AdvLow_1_2_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-14, -14], [26, 32], [52, 1], 203, 32⟩
  target := ⟨[-19, -19], [36, 43], [52, 1], 203, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_2_0_ir_w0_0 ++ lg00AdvLow_1_2_0_ir_w0_1 ++ lg00AdvLow_1_2_0_ir_w0_2 ++
      lg00AdvLow_1_2_0_ir_w0_3)]

def lg00AdvLow_1_2_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-14, -14], [26, 32], [52, 1], 203, 32⟩
  target := ⟨[-19, -20], [36, 45], [52, 1], 203, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_2_1_ir_w0_0 ++ lg00AdvLow_1_2_1_ir_w0_1 ++ lg00AdvLow_1_2_1_ir_w0_2 ++
      lg00AdvLow_1_2_1_ir_w0_3)]

def lg00AdvLow_0_310_ri : PackedAdvice where
  la := ⟨[-4, -5], [9, 11], [39, 1], 173, 32⟩
  lb := ⟨[-11, -14], [23, 29], [39, 1], 173, 32⟩
  target := ⟨[-5, -8], [11, 17], [39, 1], 173, 32⟩
  scale := 143
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_310_ri_w0_0 ++ lg00AdvLow_0_310_ri_w0_1 ++ lg00AdvLow_0_310_ri_w0_2)]

def lg00AdvLow_0_311_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 180, 32⟩
  lb := ⟨[-11, -14], [23, 29], [47, 1], 180, 32⟩
  target := ⟨[-7, -12], [15, 25], [47, 1], 180, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_311_rr_w0_0 ++ lg00AdvLow_0_311_rr_w0_1 ++ lg00AdvLow_0_311_rr_w0_2 ++
      lg00AdvLow_0_311_rr_w0_3)]

def lg00AdvLow_0_312_rr : PackedAdvice where
  la := ⟨[-4, -5], [9, 11], [39, 1], 174, 32⟩
  lb := ⟨[-11, -14], [23, 29], [39, 1], 174, 32⟩
  target := ⟨[-6, -12], [13, 25], [39, 1], 174, 32⟩
  scale := 142
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_312_rr_w0_0 ++ lg00AdvLow_0_312_rr_w0_1 ++ lg00AdvLow_0_312_rr_w0_2)]

def lg00AdvLow_0_313_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 178, 32⟩
  lb := ⟨[-11, -14], [23, 29], [47, 1], 178, 32⟩
  target := ⟨[-7, -13], [15, 27], [47, 1], 178, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_313_ri_w0_0 ++ lg00AdvLow_0_313_ri_w0_1 ++ lg00AdvLow_0_313_ri_w0_2 ++
      lg00AdvLow_0_313_ri_w0_3)]

def lg00AdvLow_0_314_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 178, 32⟩
  lb := ⟨[-11, -14], [23, 29], [47, 1], 178, 32⟩
  target := ⟨[-7, -13], [15, 27], [47, 1], 178, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_314_ri_w0_0 ++ lg00AdvLow_0_314_ri_w0_1 ++ lg00AdvLow_0_314_ri_w0_2 ++
      lg00AdvLow_0_314_ri_w0_3)]

def lg00AdvLow_0_315_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 184, 32⟩
  target := ⟨[-8, -13], [17, 27], [49, 1], 184, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_315_rr_w0_0 ++ lg00AdvLow_0_315_rr_w0_1 ++ lg00AdvLow_0_315_rr_w0_2 ++
      lg00AdvLow_0_315_rr_w0_3)]

def lg00AdvLow_1_11_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [44, 1], 199, 32⟩
  lb := ⟨[-9, -11], [20, 24], [44, 1], 199, 32⟩
  target := ⟨[-13, -15], [28, 32], [44, 1], 199, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_11_0_ir_w0_0 ++ lg00AdvLow_1_11_0_ir_w0_1 ++ lg00AdvLow_1_11_0_ir_w0_2 ++
      lg00AdvLow_1_11_0_ir_w0_3)]

def lg00AdvLow_1_11_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [44, 1], 199, 32⟩
  lb := ⟨[-9, -11], [20, 24], [44, 1], 199, 32⟩
  target := ⟨[-12, -15], [26, 32], [44, 1], 199, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_11_1_ir_w0_0 ++ lg00AdvLow_1_11_1_ir_w0_1 ++ lg00AdvLow_1_11_1_ir_w0_2 ++
      lg00AdvLow_1_11_1_ir_w0_3)]

def lg00AdvLow_0_381_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [44, 1], 150, 32⟩
  lb := ⟨[-10, -12], [23, 24], [44, 1], 150, 32⟩
  target := ⟨[-2, 0], [5, 1], [44, 1], 150, 32⟩
  scale := 149
  outLog := 112
  rounded :=
    [(lg00AdvLow_0_381_ri_w0_0 ++ lg00AdvLow_0_381_ri_w0_1 ++ lg00AdvLow_0_381_ri_w0_2 ++
      lg00AdvLow_0_381_ri_w0_3)]

def lg00AdvLow_0_383_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [45, 1], 150, 32⟩
  lb := ⟨[-10, -12], [21, 25], [45, 1], 150, 32⟩
  target := ⟨[-2, 0], [5, 1], [45, 1], 150, 32⟩
  scale := 149
  outLog := 113
  rounded :=
    [(lg00AdvLow_0_383_rr_w0_0 ++ lg00AdvLow_0_383_rr_w0_1 ++ lg00AdvLow_0_383_rr_w0_2 ++
      lg00AdvLow_0_383_rr_w0_3)]

def lg00AdvLow_0_405_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 185, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 185, 32⟩
  target := ⟨[-8, -10], [17, 21], [41, 1], 185, 32⟩
  scale := 143
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_405_rr_w0_0 ++ lg00AdvLow_0_405_rr_w0_1 ++ lg00AdvLow_0_405_rr_w0_2)]

def lg00AdvLow_1_10_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 202, 32⟩
  lb := ⟨[-9, -14], [21, 27], [47, 1], 202, 32⟩
  target := ⟨[-14, -19], [31, 38], [47, 1], 202, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_10_0_ir_w0_0 ++ lg00AdvLow_1_10_0_ir_w0_1 ++ lg00AdvLow_1_10_0_ir_w0_2 ++
      lg00AdvLow_1_10_0_ir_w0_3)]

def lg00AdvLow_1_10_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 202, 32⟩
  lb := ⟨[-9, -14], [21, 27], [47, 1], 202, 32⟩
  target := ⟨[-15, -20], [32, 40], [47, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_10_1_ir_w0_0 ++ lg00AdvLow_1_10_1_ir_w0_1 ++ lg00AdvLow_1_10_1_ir_w0_2 ++
      lg00AdvLow_1_10_1_ir_w0_3)]

def lg00AdvLow_1_12_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-16, -18], [32, 39], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_12_0_ir_w0_0 ++ lg00AdvLow_1_12_0_ir_w0_1 ++ lg00AdvLow_1_12_0_ir_w0_2 ++
      lg00AdvLow_1_12_0_ir_w0_3)]

def lg00AdvLow_1_12_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-16, -19], [32, 41], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_12_1_ir_w0_0 ++ lg00AdvLow_1_12_1_ir_w0_1 ++ lg00AdvLow_1_12_1_ir_w0_2 ++
      lg00AdvLow_1_12_1_ir_w0_3)]

def lg00AdvLow_0_744_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 172, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 172, 32⟩
  target := ⟨[-8, -9], [17, 19], [47, 1], 172, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_744_ri_w0_0 ++ lg00AdvLow_0_744_ri_w0_1 ++ lg00AdvLow_0_744_ri_w0_2 ++
      lg00AdvLow_0_744_ri_w0_3)]

def lg00AdvLow_0_745_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 175, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 175, 32⟩
  target := ⟨[-8, -10], [17, 21], [47, 1], 175, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_745_ri_w0_0 ++ lg00AdvLow_0_745_ri_w0_1 ++ lg00AdvLow_0_745_ri_w0_2 ++
      lg00AdvLow_0_745_ri_w0_3)]

def lg00AdvLow_0_746_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 179, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 179, 32⟩
  target := ⟨[-8, -11], [17, 23], [49, 1], 179, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_746_rr_w0_0 ++ lg00AdvLow_0_746_rr_w0_1 ++ lg00AdvLow_0_746_rr_w0_2 ++
      lg00AdvLow_0_746_rr_w0_3)]

def lg00AdvLow_0_747_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 180, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 180, 32⟩
  target := ⟨[-8, -11], [17, 23], [49, 1], 180, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_747_rr_w0_0 ++ lg00AdvLow_0_747_rr_w0_1 ++ lg00AdvLow_0_747_rr_w0_2 ++
      lg00AdvLow_0_747_rr_w0_3)]

def lg00AdvLow_0_748_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 173, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 173, 32⟩
  target := ⟨[-8, -9], [17, 19], [47, 1], 173, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_748_rr_w0_0 ++ lg00AdvLow_0_748_rr_w0_1 ++ lg00AdvLow_0_748_rr_w0_2 ++
      lg00AdvLow_0_748_rr_w0_3)]

def lg00AdvLow_0_749_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 173, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 173, 32⟩
  target := ⟨[-8, -9], [17, 19], [47, 1], 173, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_749_rr_w0_0 ++ lg00AdvLow_0_749_rr_w0_1 ++ lg00AdvLow_0_749_rr_w0_2 ++
      lg00AdvLow_0_749_rr_w0_3)]

def lg00AdvLow_0_750_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 174, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 174, 32⟩
  target := ⟨[-8, -10], [17, 21], [49, 1], 174, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_750_ri_w0_0 ++ lg00AdvLow_0_750_ri_w0_1 ++ lg00AdvLow_0_750_ri_w0_2 ++
      lg00AdvLow_0_750_ri_w0_3)]

def lg00AdvLow_0_751_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 175, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 175, 32⟩
  target := ⟨[-8, -10], [17, 21], [49, 1], 175, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_751_ri_w0_0 ++ lg00AdvLow_0_751_ri_w0_1 ++ lg00AdvLow_0_751_ri_w0_2 ++
      lg00AdvLow_0_751_ri_w0_3)]

def lg00AdvLow_0_752_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 173, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 173, 32⟩
  target := ⟨[-8, -9], [17, 19], [47, 1], 173, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_752_rr_w0_0 ++ lg00AdvLow_0_752_rr_w0_1 ++ lg00AdvLow_0_752_rr_w0_2 ++
      lg00AdvLow_0_752_rr_w0_3)]

def lg00AdvLow_0_753_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 176, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 176, 32⟩
  target := ⟨[-8, -11], [17, 23], [47, 1], 176, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_753_rr_w0_0 ++ lg00AdvLow_0_753_rr_w0_1 ++ lg00AdvLow_0_753_rr_w0_2 ++
      lg00AdvLow_0_753_rr_w0_3)]

def lg00AdvLow_0_754_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 177, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 177, 32⟩
  target := ⟨[-8, -11], [17, 23], [49, 1], 177, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_754_ri_w0_0 ++ lg00AdvLow_0_754_ri_w0_1 ++ lg00AdvLow_0_754_ri_w0_2 ++
      lg00AdvLow_0_754_ri_w0_3)]

def lg00AdvLow_0_755_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 178, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 178, 32⟩
  target := ⟨[-8, -11], [17, 23], [49, 1], 178, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_755_ri_w0_0 ++ lg00AdvLow_0_755_ri_w0_1 ++ lg00AdvLow_0_755_ri_w0_2 ++
      lg00AdvLow_0_755_ri_w0_3)]

def lg00AdvLow_0_756_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 174, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 174, 32⟩
  target := ⟨[-8, -10], [17, 21], [49, 1], 174, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_756_ri_w0_0 ++ lg00AdvLow_0_756_ri_w0_1 ++ lg00AdvLow_0_756_ri_w0_2 ++
      lg00AdvLow_0_756_ri_w0_3)]

def lg00AdvLow_0_757_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 177, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 177, 32⟩
  target := ⟨[-8, -11], [17, 23], [49, 1], 177, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_757_ri_w0_0 ++ lg00AdvLow_0_757_ri_w0_1 ++ lg00AdvLow_0_757_ri_w0_2 ++
      lg00AdvLow_0_757_ri_w0_3)]

def lg00AdvLow_0_759_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 175, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 175, 32⟩
  target := ⟨[-8, -10], [17, 21], [49, 1], 175, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_759_ri_w0_0 ++ lg00AdvLow_0_759_ri_w0_1 ++ lg00AdvLow_0_759_ri_w0_2 ++
      lg00AdvLow_0_759_ri_w0_3)]

def lg00AdvLow_0_760_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 178, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 178, 32⟩
  target := ⟨[-8, -11], [17, 23], [49, 1], 178, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_760_ri_w0_0 ++ lg00AdvLow_0_760_ri_w0_1 ++ lg00AdvLow_0_760_ri_w0_2 ++
      lg00AdvLow_0_760_ri_w0_3)]

def lg00AdvLow_0_842_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 184, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 184, 32⟩
  target := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_842_rr_w0_0 ++ lg00AdvLow_0_842_rr_w0_1 ++ lg00AdvLow_0_842_rr_w0_2)]

def lg00AdvLow_0_849_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [39, 1], 174, 32⟩
  lb := ⟨[-7, -9], [15, 19], [39, 1], 174, 32⟩
  target := ⟨[-5, -6], [11, 13], [39, 1], 174, 32⟩
  scale := 144
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_849_rr_w0_0 ++ lg00AdvLow_0_849_rr_w0_1 ++ lg00AdvLow_0_849_rr_w0_2)]

def lg00AdvLow_0_851_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 178, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 178, 32⟩
  target := ⟨[-6, -7], [13, 15], [41, 1], 178, 32⟩
  scale := 143
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_851_rr_w0_0 ++ lg00AdvLow_0_851_rr_w0_1 ++ lg00AdvLow_0_851_rr_w0_2)]

def lg00AdvLow_1_9_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-10, -16], [24, 30], [50, 1], 203, 32⟩
  target := ⟨[-15, -22], [33, 41], [50, 1], 203, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_9_0_ir_w0_0 ++ lg00AdvLow_1_9_0_ir_w0_1 ++ lg00AdvLow_1_9_0_ir_w0_2 ++
      lg00AdvLow_1_9_0_ir_w0_3)]

def lg00AdvLow_1_9_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-10, -16], [24, 30], [50, 1], 203, 32⟩
  target := ⟨[-14, -22], [32, 42], [50, 1], 203, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_9_1_ir_w0_0 ++ lg00AdvLow_1_9_1_ir_w0_1 ++ lg00AdvLow_1_9_1_ir_w0_2 ++
      lg00AdvLow_1_9_1_ir_w0_3)]

def lg00AdvLow_1_13_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-17, -18], [33, 41], [50, 1], 203, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_13_0_ir_w0_0 ++ lg00AdvLow_1_13_0_ir_w0_1 ++ lg00AdvLow_1_13_0_ir_w0_2 ++
      lg00AdvLow_1_13_0_ir_w0_3)]

def lg00AdvLow_1_13_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-18, -19], [34, 42], [50, 1], 203, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_13_1_ir_w0_0 ++ lg00AdvLow_1_13_1_ir_w0_1 ++ lg00AdvLow_1_13_1_ir_w0_2 ++
      lg00AdvLow_1_13_1_ir_w0_3)]

def lg00AdvLow_0_1501_ri : PackedAdvice where
  la := ⟨[-4, -4], [9, 9], [37, 1], 172, 32⟩
  lb := ⟨[-12, -14], [25, 29], [37, 1], 172, 32⟩
  target := ⟨[-8, -9], [17, 19], [37, 1], 172, 32⟩
  scale := 142
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_1501_ri_w0_0 ++ lg00AdvLow_0_1501_ri_w0_1 ++ lg00AdvLow_0_1501_ri_w0_2)]

def lg00AdvLow_0_1502_ri : PackedAdvice where
  la := ⟨[-4, -4], [9, 9], [37, 1], 174, 32⟩
  lb := ⟨[-12, -14], [25, 29], [37, 1], 174, 32⟩
  target := ⟨[-8, -10], [17, 21], [37, 1], 174, 32⟩
  scale := 142
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_1502_ri_w0_0 ++ lg00AdvLow_0_1502_ri_w0_1 ++ lg00AdvLow_0_1502_ri_w0_2)]

def lg00AdvLow_0_1503_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 176, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 176, 32⟩
  target := ⟨[-8, -11], [17, 23], [47, 1], 176, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_1503_rr_w0_0 ++ lg00AdvLow_0_1503_rr_w0_1 ++ lg00AdvLow_0_1503_rr_w0_2 ++
      lg00AdvLow_0_1503_rr_w0_3)]

def lg00AdvLow_0_1504_rr : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [43, 1], 178, 32⟩
  lb := ⟨[-12, -14], [25, 29], [43, 1], 178, 32⟩
  target := ⟨[-9, -12], [19, 25], [43, 1], 178, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_1504_rr_w0_0 ++ lg00AdvLow_0_1504_rr_w0_1 ++ lg00AdvLow_0_1504_rr_w0_2 ++
      lg00AdvLow_0_1504_rr_w0_3)]

def lg00AdvLow_0_1505_rr : PackedAdvice where
  la := ⟨[-4, -4], [9, 9], [37, 1], 173, 32⟩
  lb := ⟨[-12, -14], [25, 29], [37, 1], 173, 32⟩
  target := ⟨[-8, -10], [17, 21], [37, 1], 173, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_1505_rr_w0_0 ++ lg00AdvLow_0_1505_rr_w0_1 ++ lg00AdvLow_0_1505_rr_w0_2)]

def lg00AdvLow_0_1506_rr : PackedAdvice where
  la := ⟨[-4, -4], [9, 9], [37, 1], 173, 32⟩
  lb := ⟨[-12, -14], [25, 29], [37, 1], 173, 32⟩
  target := ⟨[-8, -10], [17, 21], [37, 1], 173, 32⟩
  scale := 142
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_1506_rr_w0_0 ++ lg00AdvLow_0_1506_rr_w0_1 ++ lg00AdvLow_0_1506_rr_w0_2)]

def lg00AdvLow_0_1507_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 175, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 175, 32⟩
  target := ⟨[-8, -11], [17, 23], [47, 1], 175, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_1507_ri_w0_0 ++ lg00AdvLow_0_1507_ri_w0_1 ++ lg00AdvLow_0_1507_ri_w0_2 ++
      lg00AdvLow_0_1507_ri_w0_3)]

def lg00AdvLow_0_1508_ri : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [43, 1], 176, 32⟩
  lb := ⟨[-12, -14], [25, 29], [43, 1], 176, 32⟩
  target := ⟨[-9, -11], [19, 23], [43, 1], 176, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_1508_ri_w0_0 ++ lg00AdvLow_0_1508_ri_w0_1 ++ lg00AdvLow_0_1508_ri_w0_2 ++
      lg00AdvLow_0_1508_ri_w0_3)]

def lg00AdvLow_0_1509_rr : PackedAdvice where
  la := ⟨[-4, -4], [9, 9], [37, 1], 173, 32⟩
  lb := ⟨[-12, -14], [25, 29], [37, 1], 173, 32⟩
  target := ⟨[-8, -10], [17, 21], [37, 1], 173, 32⟩
  scale := 142
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_1509_rr_w0_0 ++ lg00AdvLow_0_1509_rr_w0_1 ++ lg00AdvLow_0_1509_rr_w0_2)]

def lg00AdvLow_0_1510_rr : PackedAdvice where
  la := ⟨[-4, -4], [9, 9], [37, 1], 175, 32⟩
  lb := ⟨[-12, -14], [25, 29], [37, 1], 175, 32⟩
  target := ⟨[-8, -11], [17, 23], [37, 1], 175, 32⟩
  scale := 142
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_1510_rr_w0_0 ++ lg00AdvLow_0_1510_rr_w0_1 ++ lg00AdvLow_0_1510_rr_w0_2)]

def lg00AdvLow_0_1511_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 176, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 176, 32⟩
  target := ⟨[-8, -12], [17, 25], [47, 1], 176, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_1511_ri_w0_0 ++ lg00AdvLow_0_1511_ri_w0_1 ++ lg00AdvLow_0_1511_ri_w0_2 ++
      lg00AdvLow_0_1511_ri_w0_3)]

def lg00AdvLow_0_1512_ri : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [43, 1], 178, 32⟩
  lb := ⟨[-12, -14], [25, 29], [43, 1], 178, 32⟩
  target := ⟨[-9, -12], [19, 25], [43, 1], 178, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_1512_ri_w0_0 ++ lg00AdvLow_0_1512_ri_w0_1 ++ lg00AdvLow_0_1512_ri_w0_2 ++
      lg00AdvLow_0_1512_ri_w0_3)]

def lg00AdvLow_0_1513_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 175, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 175, 32⟩
  target := ⟨[-8, -11], [17, 23], [47, 1], 175, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_1513_ri_w0_0 ++ lg00AdvLow_0_1513_ri_w0_1 ++ lg00AdvLow_0_1513_ri_w0_2 ++
      lg00AdvLow_0_1513_ri_w0_3)]

def lg00AdvLow_0_1514_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 176, 32⟩
  lb := ⟨[-12, -14], [25, 29], [47, 1], 176, 32⟩
  target := ⟨[-8, -12], [17, 25], [47, 1], 176, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_1514_ri_w0_0 ++ lg00AdvLow_0_1514_ri_w0_1 ++ lg00AdvLow_0_1514_ri_w0_2 ++
      lg00AdvLow_0_1514_ri_w0_3)]

def lg00AdvLow_0_1515_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 180, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 180, 32⟩
  target := ⟨[-9, -12], [19, 25], [49, 1], 180, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_1515_rr_w0_0 ++ lg00AdvLow_0_1515_rr_w0_1 ++ lg00AdvLow_0_1515_rr_w0_2 ++
      lg00AdvLow_0_1515_rr_w0_3)]

def lg00AdvLow_0_1516_ri : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [43, 1], 176, 32⟩
  lb := ⟨[-12, -14], [25, 29], [43, 1], 176, 32⟩
  target := ⟨[-9, -11], [19, 23], [43, 1], 176, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_1516_ri_w0_0 ++ lg00AdvLow_0_1516_ri_w0_1 ++ lg00AdvLow_0_1516_ri_w0_2 ++
      lg00AdvLow_0_1516_ri_w0_3)]

def lg00AdvLow_0_1517_ri : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [43, 1], 178, 32⟩
  lb := ⟨[-12, -14], [25, 29], [43, 1], 178, 32⟩
  target := ⟨[-9, -12], [19, 25], [43, 1], 178, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_1517_ri_w0_0 ++ lg00AdvLow_0_1517_ri_w0_1 ++ lg00AdvLow_0_1517_ri_w0_2 ++
      lg00AdvLow_0_1517_ri_w0_3)]

def lg00AdvLow_0_1518_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 180, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 180, 32⟩
  target := ⟨[-9, -12], [19, 25], [49, 1], 180, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_1518_rr_w0_0 ++ lg00AdvLow_0_1518_rr_w0_1 ++ lg00AdvLow_0_1518_rr_w0_2 ++
      lg00AdvLow_0_1518_rr_w0_3)]

def lg00AdvLow_0_1519_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 181, 32⟩
  lb := ⟨[-12, -14], [25, 29], [49, 1], 181, 32⟩
  target := ⟨[-9, -12], [19, 25], [49, 1], 181, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_1519_rr_w0_0 ++ lg00AdvLow_0_1519_rr_w0_1 ++ lg00AdvLow_0_1519_rr_w0_2 ++
      lg00AdvLow_0_1519_rr_w0_3)]

def lg00AdvLow_0_1650_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 186, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 186, 32⟩
  target := ⟨[-8, -8], [17, 17], [41, 1], 186, 32⟩
  scale := 142
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_1650_rr_w0_0 ++ lg00AdvLow_0_1650_rr_w0_1 ++ lg00AdvLow_0_1650_rr_w0_2)]

def lg00AdvLow_1_19_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [44, 1], 200, 32⟩
  lb := ⟨[-10, -11], [21, 24], [44, 1], 200, 32⟩
  target := ⟨[-14, -16], [29, 34], [44, 1], 200, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_19_0_ir_w0_0 ++ lg00AdvLow_1_19_0_ir_w0_1 ++ lg00AdvLow_1_19_0_ir_w0_2 ++
      lg00AdvLow_1_19_0_ir_w0_3)]

def lg00AdvLow_1_19_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [44, 1], 200, 32⟩
  lb := ⟨[-10, -11], [21, 24], [44, 1], 200, 32⟩
  target := ⟨[-13, -16], [28, 34], [44, 1], 200, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_19_1_ir_w0_0 ++ lg00AdvLow_1_19_1_ir_w0_1 ++ lg00AdvLow_1_19_1_ir_w0_2 ++
      lg00AdvLow_1_19_1_ir_w0_3)]

def lg00AdvLow_0_1730_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [41, 1], 173, 32⟩
  lb := ⟨[-14, -12], [29, 25], [41, 1], 173, 32⟩
  target := ⟨[-7, -6], [15, 13], [41, 1], 173, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_1730_ri_w0_0 ++ lg00AdvLow_0_1730_ri_w0_1 ++ lg00AdvLow_0_1730_ri_w0_2)]

def lg00AdvLow_0_1731_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [45, 1], 178, 32⟩
  lb := ⟨[-14, -12], [29, 25], [45, 1], 178, 32⟩
  target := ⟨[-8, -7], [17, 15], [45, 1], 178, 32⟩
  scale := 143
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_1731_rr_w0_0 ++ lg00AdvLow_0_1731_rr_w0_1 ++ lg00AdvLow_0_1731_rr_w0_2 ++
      lg00AdvLow_0_1731_rr_w0_3)]

def lg00AdvLow_0_1732_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [41, 1], 174, 32⟩
  lb := ⟨[-14, -12], [29, 25], [41, 1], 174, 32⟩
  target := ⟨[-8, -7], [17, 15], [41, 1], 174, 32⟩
  scale := 143
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_1732_rr_w0_0 ++ lg00AdvLow_0_1732_rr_w0_1 ++ lg00AdvLow_0_1732_rr_w0_2)]

def lg00AdvLow_0_1733_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [45, 1], 177, 32⟩
  lb := ⟨[-14, -12], [29, 25], [45, 1], 177, 32⟩
  target := ⟨[-8, -7], [17, 15], [45, 1], 177, 32⟩
  scale := 143
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_1733_ri_w0_0 ++ lg00AdvLow_0_1733_ri_w0_1 ++ lg00AdvLow_0_1733_ri_w0_2 ++
      lg00AdvLow_0_1733_ri_w0_3)]

def lg00AdvLow_0_1734_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [45, 1], 177, 32⟩
  lb := ⟨[-14, -12], [29, 25], [45, 1], 177, 32⟩
  target := ⟨[-8, -7], [17, 15], [45, 1], 177, 32⟩
  scale := 143
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_1734_ri_w0_0 ++ lg00AdvLow_0_1734_ri_w0_1 ++ lg00AdvLow_0_1734_ri_w0_2 ++
      lg00AdvLow_0_1734_ri_w0_3)]

def lg00AdvLow_0_1763_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 186, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 186, 32⟩
  target := ⟨[-8, -8], [17, 17], [41, 1], 186, 32⟩
  scale := 142
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_1763_rr_w0_0 ++ lg00AdvLow_0_1763_rr_w0_1 ++ lg00AdvLow_0_1763_rr_w0_2)]

def lg00AdvLow_0_1777_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [37, 1], 175, 32⟩
  lb := ⟨[-7, -10], [15, 21], [37, 1], 175, 32⟩
  target := ⟨[-6, -7], [13, 15], [37, 1], 175, 32⟩
  scale := 144
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_1777_rr_w0_0 ++ lg00AdvLow_0_1777_rr_w0_1 ++ lg00AdvLow_0_1777_rr_w0_2)]

def lg00AdvLow_0_1778_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 178, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 178, 32⟩
  target := ⟨[-6, -7], [13, 15], [41, 1], 178, 32⟩
  scale := 143
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_1778_rr_w0_0 ++ lg00AdvLow_0_1778_rr_w0_1 ++ lg00AdvLow_0_1778_rr_w0_2)]

def lg00AdvLow_1_18_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [48, 1], 201, 32⟩
  lb := ⟨[-11, -14], [23, 28], [48, 1], 201, 32⟩
  target := ⟨[-14, -19], [31, 38], [48, 1], 201, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_18_0_ir_w0_0 ++ lg00AdvLow_1_18_0_ir_w0_1 ++ lg00AdvLow_1_18_0_ir_w0_2 ++
      lg00AdvLow_1_18_0_ir_w0_3)]

def lg00AdvLow_1_18_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [48, 1], 201, 32⟩
  lb := ⟨[-11, -14], [23, 28], [48, 1], 201, 32⟩
  target := ⟨[-15, -20], [32, 40], [48, 1], 201, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_1_18_1_ir_w0_0 ++ lg00AdvLow_1_18_1_ir_w0_1 ++ lg00AdvLow_1_18_1_ir_w0_2 ++
      lg00AdvLow_1_18_1_ir_w0_3)]

def lg00AdvLow_1_20_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-17, -18], [33, 40], [49, 1], 202, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_1_20_0_ir_w0_0 ++ lg00AdvLow_1_20_0_ir_w0_1 ++ lg00AdvLow_1_20_0_ir_w0_2 ++
      lg00AdvLow_1_20_0_ir_w0_3)]

def lg00AdvLow_1_20_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-16, -18], [32, 40], [49, 1], 202, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_20_1_ir_w0_0 ++ lg00AdvLow_1_20_1_ir_w0_1 ++ lg00AdvLow_1_20_1_ir_w0_2 ++
      lg00AdvLow_1_20_1_ir_w0_3)]

def lg00AdvLow_0_2429_ri : PackedAdvice where
  la := ⟨[-5, -5], [11, 11], [39, 1], 170, 32⟩
  lb := ⟨[-14, -14], [29, 29], [39, 1], 170, 32⟩
  target := ⟨[-7, -6], [15, 13], [39, 1], 170, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2429_ri_w0_0 ++ lg00AdvLow_0_2429_ri_w0_1 ++ lg00AdvLow_0_2429_ri_w0_2)]

def lg00AdvLow_0_2430_ri : PackedAdvice where
  la := ⟨[-5, -5], [11, 11], [39, 1], 171, 32⟩
  lb := ⟨[-14, -14], [29, 29], [39, 1], 171, 32⟩
  target := ⟨[-6, -8], [13, 17], [39, 1], 171, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2430_ri_w0_0 ++ lg00AdvLow_0_2430_ri_w0_1 ++ lg00AdvLow_0_2430_ri_w0_2)]

def lg00AdvLow_0_2431_rr : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [43, 1], 175, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 175, 32⟩
  target := ⟨[-7, -8], [15, 17], [43, 1], 175, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2431_rr_w0_0 ++ lg00AdvLow_0_2431_rr_w0_1 ++ lg00AdvLow_0_2431_rr_w0_2 ++
      lg00AdvLow_0_2431_rr_w0_3)]

def lg00AdvLow_0_2432_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 175, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 175, 32⟩
  target := ⟨[-7, -10], [15, 21], [45, 1], 175, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_2432_rr_w0_0 ++ lg00AdvLow_0_2432_rr_w0_1 ++ lg00AdvLow_0_2432_rr_w0_2 ++
      lg00AdvLow_0_2432_rr_w0_3)]

def lg00AdvLow_0_2433_rr : PackedAdvice where
  la := ⟨[-5, -5], [11, 11], [39, 1], 171, 32⟩
  lb := ⟨[-14, -14], [29, 29], [39, 1], 171, 32⟩
  target := ⟨[-7, -7], [15, 15], [39, 1], 171, 32⟩
  scale := 143
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_2433_rr_w0_0 ++ lg00AdvLow_0_2433_rr_w0_1 ++ lg00AdvLow_0_2433_rr_w0_2)]

def lg00AdvLow_0_2434_rr : PackedAdvice where
  la := ⟨[-5, -5], [11, 11], [39, 1], 168, 32⟩
  lb := ⟨[-14, -14], [29, 29], [39, 1], 168, 32⟩
  target := ⟨[-7, -7], [15, 15], [39, 1], 168, 32⟩
  scale := 143
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_2434_rr_w0_0 ++ lg00AdvLow_0_2434_rr_w0_1 ++ lg00AdvLow_0_2434_rr_w0_2)]

def lg00AdvLow_0_2435_ri : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [43, 1], 174, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 174, 32⟩
  target := ⟨[-8, -7], [17, 15], [43, 1], 174, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2435_ri_w0_0 ++ lg00AdvLow_0_2435_ri_w0_1 ++ lg00AdvLow_0_2435_ri_w0_2 ++
      lg00AdvLow_0_2435_ri_w0_3)]

def lg00AdvLow_0_2436_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 174, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 174, 32⟩
  target := ⟨[-8, -8], [17, 17], [45, 1], 174, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2436_ri_w0_0 ++ lg00AdvLow_0_2436_ri_w0_1 ++ lg00AdvLow_0_2436_ri_w0_2 ++
      lg00AdvLow_0_2436_ri_w0_3)]

def lg00AdvLow_0_2437_rr : PackedAdvice where
  la := ⟨[-5, -5], [11, 11], [39, 1], 168, 32⟩
  lb := ⟨[-14, -14], [29, 29], [39, 1], 168, 32⟩
  target := ⟨[-7, -7], [15, 15], [39, 1], 168, 32⟩
  scale := 143
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_2437_rr_w0_0 ++ lg00AdvLow_0_2437_rr_w0_1 ++ lg00AdvLow_0_2437_rr_w0_2)]

def lg00AdvLow_0_2438_rr : PackedAdvice where
  la := ⟨[-5, -5], [11, 11], [39, 1], 172, 32⟩
  lb := ⟨[-14, -14], [29, 29], [39, 1], 172, 32⟩
  target := ⟨[-6, -9], [13, 19], [39, 1], 172, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2438_rr_w0_0 ++ lg00AdvLow_0_2438_rr_w0_1 ++ lg00AdvLow_0_2438_rr_w0_2)]


end KAM.LG00Cert
