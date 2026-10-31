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
public import KAM.LG00Cert.Data.B3

/-!
# LG00 advice records and books, part 4 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

noncomputable def lg00AdvLow_4_3_0_1_0_ri : PackedAdvice where
  la := ⟨[-16, -17], [33, 35], [63, 1], 209, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 209, 32⟩
  target := ⟨[-21, -23], [43, 47], [63, 1], 209, 32⟩
  scale := 139
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_3_0_1_0_ri_w0_0 ++ lg00AdvLow_4_3_0_1_0_ri_w0_1 ++ lg00AdvLow_4_3_0_1_0_ri_w0_2
      ++ lg00AdvLow_4_3_0_1_0_ri_w0_3 ++ lg00AdvLow_4_3_0_1_0_ri_w0_4),
      (lg00AdvLow_4_3_0_1_0_ri_w1_0 ++ lg00AdvLow_4_3_0_1_0_ri_w1_1 ++ lg00AdvLow_4_3_0_1_0_ri_w1_2
      ++ lg00AdvLow_4_3_0_1_0_ri_w1_3 ++ lg00AdvLow_4_3_0_1_0_ri_w1_4)]

noncomputable def lg00AdvLow_4_3_0_1_1_ri : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 205, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 205, 32⟩
  target := ⟨[-20, -25], [41, 51], [63, 1], 205, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_3_0_1_1_ri_w0_0 ++ lg00AdvLow_4_3_0_1_1_ri_w0_1 ++ lg00AdvLow_4_3_0_1_1_ri_w0_2
      ++ lg00AdvLow_4_3_0_1_1_ri_w0_3 ++ lg00AdvLow_4_3_0_1_1_ri_w0_4)]

noncomputable def lg00AdvLow_4_3_1_0_0_ri : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 202, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 202, 32⟩
  target := ⟨[-20, -23], [41, 47], [63, 1], 202, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_3_1_0_0_ri_w0_0 ++ lg00AdvLow_4_3_1_0_0_ri_w0_1 ++ lg00AdvLow_4_3_1_0_0_ri_w0_2
      ++ lg00AdvLow_4_3_1_0_0_ri_w0_3 ++ lg00AdvLow_4_3_1_0_0_ri_w0_4)]

noncomputable def lg00AdvLow_4_3_1_0_1_ri : PackedAdvice where
  la := ⟨[-15, -16], [31, 33], [61, 1], 208, 32⟩
  lb := ⟨[-13, -14], [27, 29], [61, 1], 208, 32⟩
  target := ⟨[-20, -23], [41, 47], [61, 1], 208, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_3_1_0_1_ri_w0_0 ++ lg00AdvLow_4_3_1_0_1_ri_w0_1 ++ lg00AdvLow_4_3_1_0_1_ri_w0_2
      ++ lg00AdvLow_4_3_1_0_1_ri_w0_3 ++ lg00AdvLow_4_3_1_0_1_ri_w0_4)]

noncomputable def lg00AdvLow_4_3_1_1_0_ri : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 203, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 203, 32⟩
  target := ⟨[-20, -24], [41, 49], [63, 1], 203, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_3_1_1_0_ri_w0_0 ++ lg00AdvLow_4_3_1_1_0_ri_w0_1 ++ lg00AdvLow_4_3_1_1_0_ri_w0_2
      ++ lg00AdvLow_4_3_1_1_0_ri_w0_3 ++ lg00AdvLow_4_3_1_1_0_ri_w0_4)]

noncomputable def lg00AdvLow_4_3_1_1_1_ri : PackedAdvice where
  la := ⟨[-15, -16], [31, 33], [61, 1], 209, 32⟩
  lb := ⟨[-13, -14], [27, 29], [61, 1], 209, 32⟩
  target := ⟨[-20, -24], [41, 49], [61, 1], 209, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_3_1_1_1_ri_w0_0 ++ lg00AdvLow_4_3_1_1_1_ri_w0_1 ++ lg00AdvLow_4_3_1_1_1_ri_w0_2
      ++ lg00AdvLow_4_3_1_1_1_ri_w0_3 ++ lg00AdvLow_4_3_1_1_1_ri_w0_4)]

noncomputable def lg00AdvLow_4_4_0_0_0_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [63, 1], 207, 32⟩
  lb := ⟨[-16, -17], [33, 35], [63, 1], 207, 32⟩
  target := ⟨[-21, -22], [43, 45], [63, 1], 207, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_4_0_0_0_ir_w0_0 ++ lg00AdvLow_4_4_0_0_0_ir_w0_1 ++ lg00AdvLow_4_4_0_0_0_ir_w0_2
      ++ lg00AdvLow_4_4_0_0_0_ir_w0_3 ++ lg00AdvLow_4_4_0_0_0_ir_w0_4),
      (lg00AdvLow_4_4_0_0_0_ir_w1_0 ++ lg00AdvLow_4_4_0_0_0_ir_w1_1 ++ lg00AdvLow_4_4_0_0_0_ir_w1_2
      ++ lg00AdvLow_4_4_0_0_0_ir_w1_3 ++ lg00AdvLow_4_4_0_0_0_ir_w1_4)]

noncomputable def lg00AdvLow_4_4_0_0_1_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [63, 1], 203, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 203, 32⟩
  target := ⟨[-20, -23], [41, 47], [63, 1], 203, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_4_0_0_1_ir_w0_0 ++ lg00AdvLow_4_4_0_0_1_ir_w0_1 ++ lg00AdvLow_4_4_0_0_1_ir_w0_2
      ++ lg00AdvLow_4_4_0_0_1_ir_w0_3 ++ lg00AdvLow_4_4_0_0_1_ir_w0_4)]

noncomputable def lg00AdvLow_4_4_0_1_0_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [63, 1], 202, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 202, 32⟩
  target := ⟨[-20, -23], [41, 47], [63, 1], 202, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_4_0_1_0_ir_w0_0 ++ lg00AdvLow_4_4_0_1_0_ir_w0_1 ++ lg00AdvLow_4_4_0_1_0_ir_w0_2
      ++ lg00AdvLow_4_4_0_1_0_ir_w0_3 ++ lg00AdvLow_4_4_0_1_0_ir_w0_4)]

noncomputable def lg00AdvLow_4_4_0_1_1_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [61, 1], 208, 32⟩
  lb := ⟨[-15, -16], [31, 33], [61, 1], 208, 32⟩
  target := ⟨[-20, -23], [41, 47], [61, 1], 208, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_4_0_1_1_ir_w0_0 ++ lg00AdvLow_4_4_0_1_1_ir_w0_1 ++ lg00AdvLow_4_4_0_1_1_ir_w0_2
      ++ lg00AdvLow_4_4_0_1_1_ir_w0_3 ++ lg00AdvLow_4_4_0_1_1_ir_w0_4)]

noncomputable def lg00AdvLow_4_4_1_0_0_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [63, 1], 208, 32⟩
  lb := ⟨[-16, -17], [33, 35], [63, 1], 208, 32⟩
  target := ⟨[-21, -23], [42, 47], [63, 1], 208, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_4_1_0_0_ir_w0_0 ++ lg00AdvLow_4_4_1_0_0_ir_w0_1 ++ lg00AdvLow_4_4_1_0_0_ir_w0_2
      ++ lg00AdvLow_4_4_1_0_0_ir_w0_3 ++ lg00AdvLow_4_4_1_0_0_ir_w0_4),
      (lg00AdvLow_4_4_1_0_0_ir_w1_0 ++ lg00AdvLow_4_4_1_0_0_ir_w1_1 ++ lg00AdvLow_4_4_1_0_0_ir_w1_2
      ++ lg00AdvLow_4_4_1_0_0_ir_w1_3 ++ lg00AdvLow_4_4_1_0_0_ir_w1_4)]

noncomputable def lg00AdvLow_4_4_1_0_1_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [63, 1], 205, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 205, 32⟩
  target := ⟨[-19, -23], [39, 47], [63, 1], 205, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_4_1_0_1_ir_w0_0 ++ lg00AdvLow_4_4_1_0_1_ir_w0_1 ++ lg00AdvLow_4_4_1_0_1_ir_w0_2
      ++ lg00AdvLow_4_4_1_0_1_ir_w0_3 ++ lg00AdvLow_4_4_1_0_1_ir_w0_4)]

noncomputable def lg00AdvLow_4_4_1_1_0_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [63, 1], 203, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 203, 32⟩
  target := ⟨[-20, -23], [41, 47], [63, 1], 203, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_4_1_1_0_ir_w0_0 ++ lg00AdvLow_4_4_1_1_0_ir_w0_1 ++ lg00AdvLow_4_4_1_1_0_ir_w0_2
      ++ lg00AdvLow_4_4_1_1_0_ir_w0_3 ++ lg00AdvLow_4_4_1_1_0_ir_w0_4)]

noncomputable def lg00AdvLow_4_4_1_1_1_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [61, 1], 209, 32⟩
  lb := ⟨[-15, -16], [31, 33], [61, 1], 209, 32⟩
  target := ⟨[-19, -23], [39, 47], [61, 1], 209, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_4_1_1_1_ir_w0_0 ++ lg00AdvLow_4_4_1_1_1_ir_w0_1 ++ lg00AdvLow_4_4_1_1_1_ir_w0_2
      ++ lg00AdvLow_4_4_1_1_1_ir_w0_3 ++ lg00AdvLow_4_4_1_1_1_ir_w0_4)]

noncomputable def lg00AdvLow_4_5_0_0_0_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 206, 32⟩
  lb := ⟨[-16, -17], [33, 35], [55, 1], 206, 32⟩
  target := ⟨[-19, -20], [39, 41], [55, 1], 206, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_5_0_0_0_ir_w0_0 ++ lg00AdvLow_4_5_0_0_0_ir_w0_1 ++ lg00AdvLow_4_5_0_0_0_ir_w0_2
      ++ lg00AdvLow_4_5_0_0_0_ir_w0_3), (lg00AdvLow_4_5_0_0_0_ir_w1_0 ++
      lg00AdvLow_4_5_0_0_0_ir_w1_1 ++ lg00AdvLow_4_5_0_0_0_ir_w1_2 ++
      lg00AdvLow_4_5_0_0_0_ir_w1_3)]

noncomputable def lg00AdvLow_4_5_0_0_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 202, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 202, 32⟩
  target := ⟨[-18, -22], [37, 45], [55, 1], 202, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_0_0_1_ir_w0_0 ++ lg00AdvLow_4_5_0_0_1_ir_w0_1 ++ lg00AdvLow_4_5_0_0_1_ir_w0_2
      ++ lg00AdvLow_4_5_0_0_1_ir_w0_3)]

noncomputable def lg00AdvLow_4_5_0_1_0_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 201, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 201, 32⟩
  target := ⟨[-19, -21], [39, 43], [55, 1], 201, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_5_0_1_0_ir_w0_0 ++ lg00AdvLow_4_5_0_1_0_ir_w0_1 ++ lg00AdvLow_4_5_0_1_0_ir_w0_2
      ++ lg00AdvLow_4_5_0_1_0_ir_w0_3)]

noncomputable def lg00AdvLow_4_5_0_1_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [53, 1], 206, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 206, 32⟩
  target := ⟨[-18, -21], [37, 43], [53, 1], 206, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_5_0_1_1_ir_w0_0 ++ lg00AdvLow_4_5_0_1_1_ir_w0_1 ++ lg00AdvLow_4_5_0_1_1_ir_w0_2
      ++ lg00AdvLow_4_5_0_1_1_ir_w0_3)]

noncomputable def lg00AdvLow_4_5_1_0_0_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 208, 32⟩
  lb := ⟨[-16, -17], [33, 35], [55, 1], 208, 32⟩
  target := ⟨[-20, -22], [41, 45], [55, 1], 208, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_5_1_0_0_ir_w0_0 ++ lg00AdvLow_4_5_1_0_0_ir_w0_1 ++ lg00AdvLow_4_5_1_0_0_ir_w0_2
      ++ lg00AdvLow_4_5_1_0_0_ir_w0_3), (lg00AdvLow_4_5_1_0_0_ir_w1_0 ++
      lg00AdvLow_4_5_1_0_0_ir_w1_1 ++ lg00AdvLow_4_5_1_0_0_ir_w1_2 ++
      lg00AdvLow_4_5_1_0_0_ir_w1_3)]

noncomputable def lg00AdvLow_4_5_1_0_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 204, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 204, 32⟩
  target := ⟨[-20, -23], [41, 47], [55, 1], 204, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_5_1_0_1_ir_w0_0 ++ lg00AdvLow_4_5_1_0_1_ir_w0_1 ++ lg00AdvLow_4_5_1_0_1_ir_w0_2
      ++ lg00AdvLow_4_5_1_0_1_ir_w0_3)]

noncomputable def lg00AdvLow_4_5_1_1_0_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 203, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 203, 32⟩
  target := ⟨[-20, -23], [41, 47], [55, 1], 203, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_1_1_0_ir_w0_0 ++ lg00AdvLow_4_5_1_1_0_ir_w0_1 ++ lg00AdvLow_4_5_1_1_0_ir_w0_2
      ++ lg00AdvLow_4_5_1_1_0_ir_w0_3)]

noncomputable def lg00AdvLow_4_5_1_1_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [53, 1], 208, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 208, 32⟩
  target := ⟨[-19, -22], [39, 45], [53, 1], 208, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_5_1_1_1_ir_w0_0 ++ lg00AdvLow_4_5_1_1_1_ir_w0_1 ++ lg00AdvLow_4_5_1_1_1_ir_w0_2
      ++ lg00AdvLow_4_5_1_1_1_ir_w0_3)]

noncomputable def lg00AdvLow_4_5_2_0_0_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 207, 32⟩
  lb := ⟨[-16, -17], [33, 35], [55, 1], 207, 32⟩
  target := ⟨[-20, -20], [41, 41], [55, 1], 207, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_5_2_0_0_rr_w0_0 ++ lg00AdvLow_4_5_2_0_0_rr_w0_1 ++ lg00AdvLow_4_5_2_0_0_rr_w0_2
      ++ lg00AdvLow_4_5_2_0_0_rr_w0_3), (lg00AdvLow_4_5_2_0_0_rr_w1_0 ++
      lg00AdvLow_4_5_2_0_0_rr_w1_1 ++ lg00AdvLow_4_5_2_0_0_rr_w1_2 ++
      lg00AdvLow_4_5_2_0_0_rr_w1_3)]

noncomputable def lg00AdvLow_4_5_2_0_1_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 202, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 202, 32⟩
  target := ⟨[-19, -21], [39, 43], [55, 1], 202, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_5_2_0_1_rr_w0_0 ++ lg00AdvLow_4_5_2_0_1_rr_w0_1 ++ lg00AdvLow_4_5_2_0_1_rr_w0_2
      ++ lg00AdvLow_4_5_2_0_1_rr_w0_3)]

noncomputable def lg00AdvLow_4_5_2_1_0_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 202, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 202, 32⟩
  target := ⟨[-19, -21], [39, 43], [55, 1], 202, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_2_1_0_rr_w0_0 ++ lg00AdvLow_4_5_2_1_0_rr_w0_1 ++ lg00AdvLow_4_5_2_1_0_rr_w0_2
      ++ lg00AdvLow_4_5_2_1_0_rr_w0_3)]

noncomputable def lg00AdvLow_4_5_2_1_1_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [53, 1], 207, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 207, 32⟩
  target := ⟨[-19, -21], [39, 43], [53, 1], 207, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_2_1_1_rr_w0_0 ++ lg00AdvLow_4_5_2_1_1_rr_w0_1 ++ lg00AdvLow_4_5_2_1_1_rr_w0_2
      ++ lg00AdvLow_4_5_2_1_1_rr_w0_3)]

noncomputable def lg00AdvLow_4_5_3_0_0_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 207, 32⟩
  lb := ⟨[-16, -17], [33, 35], [55, 1], 207, 32⟩
  target := ⟨[-20, -21], [41, 43], [55, 1], 207, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_5_3_0_0_rr_w0_0 ++ lg00AdvLow_4_5_3_0_0_rr_w0_1 ++ lg00AdvLow_4_5_3_0_0_rr_w0_2
      ++ lg00AdvLow_4_5_3_0_0_rr_w0_3), (lg00AdvLow_4_5_3_0_0_rr_w1_0 ++
      lg00AdvLow_4_5_3_0_0_rr_w1_1 ++ lg00AdvLow_4_5_3_0_0_rr_w1_2 ++
      lg00AdvLow_4_5_3_0_0_rr_w1_3)]

noncomputable def lg00AdvLow_4_5_3_0_1_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 204, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 204, 32⟩
  target := ⟨[-19, -23], [39, 47], [55, 1], 204, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_3_0_1_rr_w0_0 ++ lg00AdvLow_4_5_3_0_1_rr_w0_1 ++ lg00AdvLow_4_5_3_0_1_rr_w0_2
      ++ lg00AdvLow_4_5_3_0_1_rr_w0_3)]

noncomputable def lg00AdvLow_4_5_3_1_0_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 202, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 202, 32⟩
  target := ⟨[-19, -22], [39, 45], [55, 1], 202, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_5_3_1_0_rr_w0_0 ++ lg00AdvLow_4_5_3_1_0_rr_w0_1 ++ lg00AdvLow_4_5_3_1_0_rr_w0_2
      ++ lg00AdvLow_4_5_3_1_0_rr_w0_3)]

noncomputable def lg00AdvLow_4_5_3_1_1_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [53, 1], 208, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 208, 32⟩
  target := ⟨[-19, -22], [39, 45], [53, 1], 208, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_3_1_1_rr_w0_0 ++ lg00AdvLow_4_5_3_1_1_rr_w0_1 ++ lg00AdvLow_4_5_3_1_1_rr_w0_2
      ++ lg00AdvLow_4_5_3_1_1_rr_w0_3)]

noncomputable def lg00AdvLow_4_6_0_0_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 207, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 207, 32⟩
  target := ⟨[-18, -20], [37, 41], [49, 1], 207, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_6_0_0_0_ri_w0_0 ++ lg00AdvLow_4_6_0_0_0_ri_w0_1 ++ lg00AdvLow_4_6_0_0_0_ri_w0_2
      ++ lg00AdvLow_4_6_0_0_0_ri_w0_3)]

noncomputable def lg00AdvLow_4_6_0_0_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 200, 32⟩
  target := ⟨[-16, -21], [33, 43], [49, 1], 200, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_0_0_1_ri_w0_0 ++ lg00AdvLow_4_6_0_0_1_ri_w0_1 ++ lg00AdvLow_4_6_0_0_1_ri_w0_2
      ++ lg00AdvLow_4_6_0_0_1_ri_w0_3)]

noncomputable def lg00AdvLow_4_6_0_1_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 207, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 207, 32⟩
  target := ⟨[-17, -20], [35, 41], [49, 1], 207, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_0_1_0_ri_w0_0 ++ lg00AdvLow_4_6_0_1_0_ri_w0_1 ++ lg00AdvLow_4_6_0_1_0_ri_w0_2
      ++ lg00AdvLow_4_6_0_1_0_ri_w0_3)]

noncomputable def lg00AdvLow_4_6_0_1_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-16, -21], [33, 43], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_0_1_1_ri_w0_0 ++ lg00AdvLow_4_6_0_1_1_ri_w0_1 ++ lg00AdvLow_4_6_0_1_1_ri_w0_2
      ++ lg00AdvLow_4_6_0_1_1_ri_w0_3)]

noncomputable def lg00AdvLow_4_6_1_0_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-19, -21], [39, 43], [49, 1], 202, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_6_1_0_0_ri_w0_0 ++ lg00AdvLow_4_6_1_0_0_ri_w0_1 ++ lg00AdvLow_4_6_1_0_0_ri_w0_2
      ++ lg00AdvLow_4_6_1_0_0_ri_w0_3)]

noncomputable def lg00AdvLow_4_6_1_0_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 207, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 207, 32⟩
  target := ⟨[-18, -22], [37, 45], [49, 1], 207, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_1_0_1_ri_w0_0 ++ lg00AdvLow_4_6_1_0_1_ri_w0_1 ++ lg00AdvLow_4_6_1_0_1_ri_w0_2
      ++ lg00AdvLow_4_6_1_0_1_ri_w0_3)]

noncomputable def lg00AdvLow_4_6_1_1_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 203, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 203, 32⟩
  target := ⟨[-18, -22], [37, 45], [49, 1], 203, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_1_1_0_ri_w0_0 ++ lg00AdvLow_4_6_1_1_0_ri_w0_1 ++ lg00AdvLow_4_6_1_1_0_ri_w0_2
      ++ lg00AdvLow_4_6_1_1_0_ri_w0_3)]

noncomputable def lg00AdvLow_4_6_1_1_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 209, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 209, 32⟩
  target := ⟨[-18, -23], [37, 47], [49, 1], 209, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_6_1_1_1_ri_w0_0 ++ lg00AdvLow_4_6_1_1_1_ri_w0_1 ++ lg00AdvLow_4_6_1_1_1_ri_w0_2
      ++ lg00AdvLow_4_6_1_1_1_ri_w0_3)]

noncomputable def lg00AdvLow_4_6_2_0_0_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 201, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 201, 32⟩
  target := ⟨[-18, -19], [37, 39], [49, 1], 201, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_2_0_0_ii_w0_0 ++ lg00AdvLow_4_6_2_0_0_ii_w0_1 ++ lg00AdvLow_4_6_2_0_0_ii_w0_2
      ++ lg00AdvLow_4_6_2_0_0_ii_w0_3)]

noncomputable def lg00AdvLow_4_6_2_0_1_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-17, -20], [35, 41], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_2_0_1_ii_w0_0 ++ lg00AdvLow_4_6_2_0_1_ii_w0_1 ++ lg00AdvLow_4_6_2_0_1_ii_w0_2
      ++ lg00AdvLow_4_6_2_0_1_ii_w0_3)]

noncomputable def lg00AdvLow_4_6_2_1_0_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-17, -20], [35, 41], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_2_1_0_ii_w0_0 ++ lg00AdvLow_4_6_2_1_0_ii_w0_1 ++ lg00AdvLow_4_6_2_1_0_ii_w0_2
      ++ lg00AdvLow_4_6_2_1_0_ii_w0_3)]

noncomputable def lg00AdvLow_4_6_2_1_1_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 203, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 203, 32⟩
  target := ⟨[-17, -21], [35, 43], [49, 1], 203, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_6_2_1_1_ii_w0_0 ++ lg00AdvLow_4_6_2_1_1_ii_w0_1 ++ lg00AdvLow_4_6_2_1_1_ii_w0_2
      ++ lg00AdvLow_4_6_2_1_1_ii_w0_3)]

noncomputable def lg00AdvLow_4_6_3_0_0_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 201, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 201, 32⟩
  target := ⟨[-18, -20], [37, 41], [49, 1], 201, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_3_0_0_ii_w0_0 ++ lg00AdvLow_4_6_3_0_0_ii_w0_1 ++ lg00AdvLow_4_6_3_0_0_ii_w0_2
      ++ lg00AdvLow_4_6_3_0_0_ii_w0_3)]

noncomputable def lg00AdvLow_4_6_3_0_1_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-17, -21], [35, 43], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_3_0_1_ii_w0_0 ++ lg00AdvLow_4_6_3_0_1_ii_w0_1 ++ lg00AdvLow_4_6_3_0_1_ii_w0_2
      ++ lg00AdvLow_4_6_3_0_1_ii_w0_3)]

noncomputable def lg00AdvLow_4_6_3_1_0_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-17, -21], [35, 43], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_3_1_0_ii_w0_0 ++ lg00AdvLow_4_6_3_1_0_ii_w0_1 ++ lg00AdvLow_4_6_3_1_0_ii_w0_2
      ++ lg00AdvLow_4_6_3_1_0_ii_w0_3)]

noncomputable def lg00AdvLow_4_6_3_1_1_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 203, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 203, 32⟩
  target := ⟨[-17, -22], [35, 45], [49, 1], 203, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_6_3_1_1_ii_w0_0 ++ lg00AdvLow_4_6_3_1_1_ii_w0_1 ++ lg00AdvLow_4_6_3_1_1_ii_w0_2
      ++ lg00AdvLow_4_6_3_1_1_ii_w0_3)]

noncomputable def lg00AdvLow_4_7_0_0_0_ii : PackedAdvice where
  la := ⟨[-10, -12], [23, 24], [52, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [52, 1], 197, 32⟩
  target := ⟨[-17, -18], [35, 37], [52, 1], 197, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_7_0_0_0_ii_w0_0 ++ lg00AdvLow_4_7_0_0_0_ii_w0_1 ++ lg00AdvLow_4_7_0_0_0_ii_w0_2
      ++ lg00AdvLow_4_7_0_0_0_ii_w0_3)]

noncomputable def lg00AdvLow_4_7_0_0_1_ii : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 198, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 198, 32⟩
  target := ⟨[-15, -19], [31, 39], [47, 1], 198, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_7_0_0_1_ii_w0_0 ++ lg00AdvLow_4_7_0_0_1_ii_w0_1 ++ lg00AdvLow_4_7_0_0_1_ii_w0_2
      ++ lg00AdvLow_4_7_0_0_1_ii_w0_3)]

noncomputable def lg00AdvLow_4_7_0_0_2_rr : PackedAdvice where
  la := ⟨[-14, -12], [29, 25], [53, 1], 207, 32⟩
  lb := ⟨[-14, -14], [29, 29], [53, 1], 207, 32⟩
  target := ⟨[-18, -19], [37, 39], [53, 1], 207, 32⟩
  scale := 140
  outLog := 134
  rounded :=
    [(lg00AdvLow_4_7_0_0_2_rr_w0_0 ++ lg00AdvLow_4_7_0_0_2_rr_w0_1 ++ lg00AdvLow_4_7_0_0_2_rr_w0_2
      ++ lg00AdvLow_4_7_0_0_2_rr_w0_3)]

noncomputable def lg00AdvLow_4_7_0_0_3_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [57, 1], 201, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 201, 32⟩
  target := ⟨[-17, -22], [35, 45], [57, 1], 201, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_0_0_3_rr_w0_0 ++ lg00AdvLow_4_7_0_0_3_rr_w0_1 ++ lg00AdvLow_4_7_0_0_3_rr_w0_2
      ++ lg00AdvLow_4_7_0_0_3_rr_w0_3 ++ lg00AdvLow_4_7_0_0_3_rr_w0_4)]

noncomputable def lg00AdvLow_4_7_0_1_0_ii : PackedAdvice where
  la := ⟨[-10, -12], [23, 24], [52, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [52, 1], 197, 32⟩
  target := ⟨[-17, -17], [35, 35], [52, 1], 197, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_0_1_0_ii_w0_0 ++ lg00AdvLow_4_7_0_1_0_ii_w0_1 ++ lg00AdvLow_4_7_0_1_0_ii_w0_2
      ++ lg00AdvLow_4_7_0_1_0_ii_w0_3)]

noncomputable def lg00AdvLow_4_7_0_1_1_ii : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 198, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 198, 32⟩
  target := ⟨[-15, -19], [31, 39], [47, 1], 198, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_0_1_1_ii_w0_0 ++ lg00AdvLow_4_7_0_1_1_ii_w0_1 ++ lg00AdvLow_4_7_0_1_1_ii_w0_2
      ++ lg00AdvLow_4_7_0_1_1_ii_w0_3)]

noncomputable def lg00AdvLow_4_7_0_1_2_rr : PackedAdvice where
  la := ⟨[-14, -12], [29, 25], [53, 1], 202, 32⟩
  lb := ⟨[-13, -14], [27, 29], [53, 1], 202, 32⟩
  target := ⟨[-17, -18], [35, 37], [53, 1], 202, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_0_1_2_rr_w0_0 ++ lg00AdvLow_4_7_0_1_2_rr_w0_1 ++ lg00AdvLow_4_7_0_1_2_rr_w0_2
      ++ lg00AdvLow_4_7_0_1_2_rr_w0_3)]

noncomputable def lg00AdvLow_4_7_0_1_3_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [57, 1], 208, 32⟩
  lb := ⟨[-13, -14], [27, 29], [57, 1], 208, 32⟩
  target := ⟨[-17, -21], [35, 43], [57, 1], 208, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_0_1_3_rr_w0_0 ++ lg00AdvLow_4_7_0_1_3_rr_w0_1 ++ lg00AdvLow_4_7_0_1_3_rr_w0_2
      ++ lg00AdvLow_4_7_0_1_3_rr_w0_3 ++ lg00AdvLow_4_7_0_1_3_rr_w0_4)]

noncomputable def lg00AdvLow_4_7_1_0_0_ii : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 200, 32⟩
  target := ⟨[-17, -19], [35, 39], [49, 1], 200, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_1_0_0_ii_w0_0 ++ lg00AdvLow_4_7_1_0_0_ii_w0_1 ++ lg00AdvLow_4_7_1_0_0_ii_w0_2
      ++ lg00AdvLow_4_7_1_0_0_ii_w0_3)]

noncomputable def lg00AdvLow_4_7_1_0_1_ii : PackedAdvice where
  la := ⟨[-8, -13], [18, 28], [56, 1], 200, 32⟩
  lb := ⟨[-13, -14], [27, 29], [56, 1], 200, 32⟩
  target := ⟨[-17, -21], [35, 43], [56, 1], 200, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_1_0_1_ii_w0_0 ++ lg00AdvLow_4_7_1_0_1_ii_w0_1 ++ lg00AdvLow_4_7_1_0_1_ii_w0_2
      ++ lg00AdvLow_4_7_1_0_1_ii_w0_3)]

noncomputable def lg00AdvLow_4_7_1_0_2_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [57, 1], 208, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 208, 32⟩
  target := ⟨[-18, -21], [37, 43], [57, 1], 208, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_7_1_0_2_rr_w0_0 ++ lg00AdvLow_4_7_1_0_2_rr_w0_1 ++ lg00AdvLow_4_7_1_0_2_rr_w0_2
      ++ lg00AdvLow_4_7_1_0_2_rr_w0_3 ++ lg00AdvLow_4_7_1_0_2_rr_w0_4)]

noncomputable def lg00AdvLow_4_7_1_0_3_rr : PackedAdvice where
  la := ⟨[-10, -14], [21, 29], [57, 1], 204, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 204, 32⟩
  target := ⟨[-18, -23], [37, 47], [57, 1], 204, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_7_1_0_3_rr_w0_0 ++ lg00AdvLow_4_7_1_0_3_rr_w0_1 ++ lg00AdvLow_4_7_1_0_3_rr_w0_2
      ++ lg00AdvLow_4_7_1_0_3_rr_w0_3 ++ lg00AdvLow_4_7_1_0_3_rr_w0_4)]

noncomputable def lg00AdvLow_4_7_1_1_0_ii : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 200, 32⟩
  target := ⟨[-17, -19], [35, 39], [49, 1], 200, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_7_1_1_0_ii_w0_0 ++ lg00AdvLow_4_7_1_1_0_ii_w0_1 ++ lg00AdvLow_4_7_1_1_0_ii_w0_2
      ++ lg00AdvLow_4_7_1_1_0_ii_w0_3)]

noncomputable def lg00AdvLow_4_7_1_1_1_ii : PackedAdvice where
  la := ⟨[-8, -13], [18, 28], [56, 1], 200, 32⟩
  lb := ⟨[-13, -14], [27, 29], [56, 1], 200, 32⟩
  target := ⟨[-17, -21], [35, 43], [56, 1], 200, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_1_1_1_ii_w0_0 ++ lg00AdvLow_4_7_1_1_1_ii_w0_1 ++ lg00AdvLow_4_7_1_1_1_ii_w0_2
      ++ lg00AdvLow_4_7_1_1_1_ii_w0_3)]

noncomputable def lg00AdvLow_4_7_1_1_2_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [57, 1], 204, 32⟩
  lb := ⟨[-13, -14], [27, 29], [57, 1], 204, 32⟩
  target := ⟨[-17, -20], [35, 41], [57, 1], 204, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_1_1_2_rr_w0_0 ++ lg00AdvLow_4_7_1_1_2_rr_w0_1 ++ lg00AdvLow_4_7_1_1_2_rr_w0_2
      ++ lg00AdvLow_4_7_1_1_2_rr_w0_3 ++ lg00AdvLow_4_7_1_1_2_rr_w0_4)]

noncomputable def lg00AdvLow_4_7_1_1_3_rr : PackedAdvice where
  la := ⟨[-10, -14], [21, 29], [57, 1], 211, 32⟩
  lb := ⟨[-13, -14], [27, 29], [57, 1], 211, 32⟩
  target := ⟨[-17, -22], [35, 45], [57, 1], 211, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_1_1_3_rr_w0_0 ++ lg00AdvLow_4_7_1_1_3_rr_w0_1 ++ lg00AdvLow_4_7_1_1_3_rr_w0_2
      ++ lg00AdvLow_4_7_1_1_3_rr_w0_3 ++ lg00AdvLow_4_7_1_1_3_rr_w0_4)]

noncomputable def lg00AdvLow_4_7_2_0_0_ri : PackedAdvice where
  la := ⟨[-7, -7], [15, 15], [43, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 195, 32⟩
  target := ⟨[-16, -16], [33, 33], [43, 1], 195, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_2_0_0_ri_w0_0 ++ lg00AdvLow_4_7_2_0_0_ri_w0_1 ++ lg00AdvLow_4_7_2_0_0_ri_w0_2
      ++ lg00AdvLow_4_7_2_0_0_ri_w0_3)]

noncomputable def lg00AdvLow_4_7_2_0_1_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 195, 32⟩
  lb := ⟨[-13, -14], [27, 29], [45, 1], 195, 32⟩
  target := ⟨[-16, -18], [33, 37], [45, 1], 195, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_2_0_1_ri_w0_0 ++ lg00AdvLow_4_7_2_0_1_ri_w0_1 ++ lg00AdvLow_4_7_2_0_1_ri_w0_2
      ++ lg00AdvLow_4_7_2_0_1_ri_w0_3)]

noncomputable def lg00AdvLow_4_7_2_0_2_ir : PackedAdvice where
  la := ⟨[-10, -12], [23, 24], [52, 1], 203, 32⟩
  lb := ⟨[-14, -14], [29, 29], [52, 1], 203, 32⟩
  target := ⟨[-17, -18], [35, 37], [52, 1], 203, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_7_2_0_2_ir_w0_0 ++ lg00AdvLow_4_7_2_0_2_ir_w0_1 ++ lg00AdvLow_4_7_2_0_2_ir_w0_2
      ++ lg00AdvLow_4_7_2_0_2_ir_w0_3)]

noncomputable def lg00AdvLow_4_7_2_0_3_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 198, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 198, 32⟩
  target := ⟨[-17, -20], [35, 41], [49, 1], 198, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_2_0_3_ir_w0_0 ++ lg00AdvLow_4_7_2_0_3_ir_w0_1 ++ lg00AdvLow_4_7_2_0_3_ir_w0_2
      ++ lg00AdvLow_4_7_2_0_3_ir_w0_3)]

noncomputable def lg00AdvLow_4_7_2_1_0_ri : PackedAdvice where
  la := ⟨[-7, -7], [15, 15], [43, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 195, 32⟩
  target := ⟨[-16, -16], [33, 33], [43, 1], 195, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_2_1_0_ri_w0_0 ++ lg00AdvLow_4_7_2_1_0_ri_w0_1 ++ lg00AdvLow_4_7_2_1_0_ri_w0_2
      ++ lg00AdvLow_4_7_2_1_0_ri_w0_3)]

noncomputable def lg00AdvLow_4_7_2_1_1_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 195, 32⟩
  lb := ⟨[-13, -14], [27, 29], [45, 1], 195, 32⟩
  target := ⟨[-15, -17], [31, 35], [45, 1], 195, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_7_2_1_1_ri_w0_0 ++ lg00AdvLow_4_7_2_1_1_ri_w0_1 ++ lg00AdvLow_4_7_2_1_1_ri_w0_2
      ++ lg00AdvLow_4_7_2_1_1_ri_w0_3)]

noncomputable def lg00AdvLow_4_7_2_1_2_ir : PackedAdvice where
  la := ⟨[-10, -12], [23, 24], [52, 1], 199, 32⟩
  lb := ⟨[-13, -14], [27, 29], [52, 1], 199, 32⟩
  target := ⟨[-17, -17], [35, 35], [52, 1], 199, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_2_1_2_ir_w0_0 ++ lg00AdvLow_4_7_2_1_2_ir_w0_1 ++ lg00AdvLow_4_7_2_1_2_ir_w0_2
      ++ lg00AdvLow_4_7_2_1_2_ir_w0_3)]

noncomputable def lg00AdvLow_4_7_2_1_3_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 205, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 205, 32⟩
  target := ⟨[-16, -20], [33, 41], [49, 1], 205, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_7_2_1_3_ir_w0_0 ++ lg00AdvLow_4_7_2_1_3_ir_w0_1 ++ lg00AdvLow_4_7_2_1_3_ir_w0_2
      ++ lg00AdvLow_4_7_2_1_3_ir_w0_3)]

noncomputable def lg00AdvLow_4_7_3_0_0_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 195, 32⟩
  target := ⟨[-16, -18], [33, 37], [45, 1], 195, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_3_0_0_ri_w0_0 ++ lg00AdvLow_4_7_3_0_0_ri_w0_1 ++ lg00AdvLow_4_7_3_0_0_ri_w0_2
      ++ lg00AdvLow_4_7_3_0_0_ri_w0_3)]

noncomputable def lg00AdvLow_4_7_3_0_1_ri : PackedAdvice where
  la := ⟨[-6, -9], [13, 19], [47, 1], 197, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 197, 32⟩
  target := ⟨[-15, -19], [31, 39], [47, 1], 197, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_7_3_0_1_ri_w0_0 ++ lg00AdvLow_4_7_3_0_1_ri_w0_1 ++ lg00AdvLow_4_7_3_0_1_ri_w0_2
      ++ lg00AdvLow_4_7_3_0_1_ri_w0_3)]

noncomputable def lg00AdvLow_4_7_3_0_2_ir : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 204, 32⟩
  lb := ⟨[-14, -14], [29, 29], [47, 1], 204, 32⟩
  target := ⟨[-16, -18], [33, 37], [47, 1], 204, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_3_0_2_ir_w0_0 ++ lg00AdvLow_4_7_3_0_2_ir_w0_1 ++ lg00AdvLow_4_7_3_0_2_ir_w0_2
      ++ lg00AdvLow_4_7_3_0_2_ir_w0_3)]

noncomputable def lg00AdvLow_4_7_3_0_3_ir : PackedAdvice where
  la := ⟨[-8, -13], [18, 28], [56, 1], 198, 32⟩
  lb := ⟨[-14, -14], [29, 29], [56, 1], 198, 32⟩
  target := ⟨[-17, -21], [35, 43], [56, 1], 198, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_3_0_3_ir_w0_0 ++ lg00AdvLow_4_7_3_0_3_ir_w0_1 ++ lg00AdvLow_4_7_3_0_3_ir_w0_2
      ++ lg00AdvLow_4_7_3_0_3_ir_w0_3)]

noncomputable def lg00AdvLow_4_7_3_1_0_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 195, 32⟩
  target := ⟨[-16, -17], [33, 35], [45, 1], 195, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_3_1_0_ri_w0_0 ++ lg00AdvLow_4_7_3_1_0_ri_w0_1 ++ lg00AdvLow_4_7_3_1_0_ri_w0_2
      ++ lg00AdvLow_4_7_3_1_0_ri_w0_3)]

noncomputable def lg00AdvLow_4_7_3_1_1_ri : PackedAdvice where
  la := ⟨[-6, -9], [13, 19], [47, 1], 197, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 197, 32⟩
  target := ⟨[-15, -19], [31, 39], [47, 1], 197, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_3_1_1_ri_w0_0 ++ lg00AdvLow_4_7_3_1_1_ri_w0_1 ++ lg00AdvLow_4_7_3_1_1_ri_w0_2
      ++ lg00AdvLow_4_7_3_1_1_ri_w0_3)]

noncomputable def lg00AdvLow_4_7_3_1_2_ir : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 199, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 199, 32⟩
  target := ⟨[-16, -18], [33, 37], [47, 1], 199, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_3_1_2_ir_w0_0 ++ lg00AdvLow_4_7_3_1_2_ir_w0_1 ++ lg00AdvLow_4_7_3_1_2_ir_w0_2
      ++ lg00AdvLow_4_7_3_1_2_ir_w0_3)]

noncomputable def lg00AdvLow_4_7_3_1_3_ir : PackedAdvice where
  la := ⟨[-8, -13], [18, 28], [56, 1], 206, 32⟩
  lb := ⟨[-13, -14], [27, 29], [56, 1], 206, 32⟩
  target := ⟨[-17, -21], [35, 43], [56, 1], 206, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_3_1_3_ir_w0_0 ++ lg00AdvLow_4_7_3_1_3_ir_w0_1 ++ lg00AdvLow_4_7_3_1_3_ir_w0_2
      ++ lg00AdvLow_4_7_3_1_3_ir_w0_3)]

noncomputable def lg00AdvLow_4_8_0_0_0_ii : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  target := ⟨[-20, -20], [41, 41], [57, 1], 197, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_0_0_0_ii_w0_0 ++ lg00AdvLow_4_8_0_0_0_ii_w0_1 ++ lg00AdvLow_4_8_0_0_0_ii_w0_2
      ++ lg00AdvLow_4_8_0_0_0_ii_w0_3 ++ lg00AdvLow_4_8_0_0_0_ii_w0_4)]

noncomputable def lg00AdvLow_4_8_0_0_1_ii : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  target := ⟨[-19, -22], [39, 45], [57, 1], 197, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_0_0_1_ii_w0_0 ++ lg00AdvLow_4_8_0_0_1_ii_w0_1 ++ lg00AdvLow_4_8_0_0_1_ii_w0_2
      ++ lg00AdvLow_4_8_0_0_1_ii_w0_3 ++ lg00AdvLow_4_8_0_0_1_ii_w0_4)]

noncomputable def lg00AdvLow_4_8_0_0_2_rr : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 207, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 207, 32⟩
  target := ⟨[-20, -21], [41, 43], [57, 1], 207, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_0_0_2_rr_w0_0 ++ lg00AdvLow_4_8_0_0_2_rr_w0_1 ++ lg00AdvLow_4_8_0_0_2_rr_w0_2
      ++ lg00AdvLow_4_8_0_0_2_rr_w0_3 ++ lg00AdvLow_4_8_0_0_2_rr_w0_4)]

noncomputable def lg00AdvLow_4_8_0_0_3_rr : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 201, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 201, 32⟩
  target := ⟨[-20, -22], [41, 45], [57, 1], 201, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_0_0_3_rr_w0_0 ++ lg00AdvLow_4_8_0_0_3_rr_w0_1 ++ lg00AdvLow_4_8_0_0_3_rr_w0_2
      ++ lg00AdvLow_4_8_0_0_3_rr_w0_3 ++ lg00AdvLow_4_8_0_0_3_rr_w0_4)]

noncomputable def lg00AdvLow_4_8_0_1_0_ii : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  target := ⟨[-20, -21], [41, 43], [57, 1], 200, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_8_0_1_0_ii_w0_0 ++ lg00AdvLow_4_8_0_1_0_ii_w0_1 ++ lg00AdvLow_4_8_0_1_0_ii_w0_2
      ++ lg00AdvLow_4_8_0_1_0_ii_w0_3 ++ lg00AdvLow_4_8_0_1_0_ii_w0_4)]

noncomputable def lg00AdvLow_4_8_0_1_1_ii : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  target := ⟨[-19, -22], [39, 45], [57, 1], 200, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_8_0_1_1_ii_w0_0 ++ lg00AdvLow_4_8_0_1_1_ii_w0_1 ++ lg00AdvLow_4_8_0_1_1_ii_w0_2
      ++ lg00AdvLow_4_8_0_1_1_ii_w0_3 ++ lg00AdvLow_4_8_0_1_1_ii_w0_4)]

noncomputable def lg00AdvLow_4_8_0_1_2_rr : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 208, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 208, 32⟩
  target := ⟨[-20, -21], [41, 43], [57, 1], 208, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_0_1_2_rr_w0_0 ++ lg00AdvLow_4_8_0_1_2_rr_w0_1 ++ lg00AdvLow_4_8_0_1_2_rr_w0_2
      ++ lg00AdvLow_4_8_0_1_2_rr_w0_3 ++ lg00AdvLow_4_8_0_1_2_rr_w0_4)]

noncomputable def lg00AdvLow_4_8_0_1_3_rr : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 204, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 204, 32⟩
  target := ⟨[-19, -23], [39, 47], [57, 1], 204, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_8_0_1_3_rr_w0_0 ++ lg00AdvLow_4_8_0_1_3_rr_w0_1 ++ lg00AdvLow_4_8_0_1_3_rr_w0_2
      ++ lg00AdvLow_4_8_0_1_3_rr_w0_3 ++ lg00AdvLow_4_8_0_1_3_rr_w0_4)]

noncomputable def lg00AdvLow_4_8_1_0_0_ii : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  target := ⟨[-20, -20], [41, 41], [57, 1], 197, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_1_0_0_ii_w0_0 ++ lg00AdvLow_4_8_1_0_0_ii_w0_1 ++ lg00AdvLow_4_8_1_0_0_ii_w0_2
      ++ lg00AdvLow_4_8_1_0_0_ii_w0_3 ++ lg00AdvLow_4_8_1_0_0_ii_w0_4)]

noncomputable def lg00AdvLow_4_8_1_0_1_ii : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  target := ⟨[-19, -21], [39, 43], [57, 1], 197, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_1_0_1_ii_w0_0 ++ lg00AdvLow_4_8_1_0_1_ii_w0_1 ++ lg00AdvLow_4_8_1_0_1_ii_w0_2
      ++ lg00AdvLow_4_8_1_0_1_ii_w0_3 ++ lg00AdvLow_4_8_1_0_1_ii_w0_4)]

noncomputable def lg00AdvLow_4_8_1_0_2_rr : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 202, 32⟩
  target := ⟨[-20, -21], [41, 43], [57, 1], 202, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_8_1_0_2_rr_w0_0 ++ lg00AdvLow_4_8_1_0_2_rr_w0_1 ++ lg00AdvLow_4_8_1_0_2_rr_w0_2
      ++ lg00AdvLow_4_8_1_0_2_rr_w0_3 ++ lg00AdvLow_4_8_1_0_2_rr_w0_4)]

noncomputable def lg00AdvLow_4_8_1_0_3_rr : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 208, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 208, 32⟩
  target := ⟨[-19, -23], [39, 47], [57, 1], 208, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_8_1_0_3_rr_w0_0 ++ lg00AdvLow_4_8_1_0_3_rr_w0_1 ++ lg00AdvLow_4_8_1_0_3_rr_w0_2
      ++ lg00AdvLow_4_8_1_0_3_rr_w0_3 ++ lg00AdvLow_4_8_1_0_3_rr_w0_4)]

noncomputable def lg00AdvLow_4_8_1_1_0_ii : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  target := ⟨[-19, -21], [39, 43], [57, 1], 200, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_8_1_1_0_ii_w0_0 ++ lg00AdvLow_4_8_1_1_0_ii_w0_1 ++ lg00AdvLow_4_8_1_1_0_ii_w0_2
      ++ lg00AdvLow_4_8_1_1_0_ii_w0_3 ++ lg00AdvLow_4_8_1_1_0_ii_w0_4)]

noncomputable def lg00AdvLow_4_8_1_1_1_ii : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  target := ⟨[-18, -22], [37, 45], [57, 1], 200, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_1_1_1_ii_w0_0 ++ lg00AdvLow_4_8_1_1_1_ii_w0_1 ++ lg00AdvLow_4_8_1_1_1_ii_w0_2
      ++ lg00AdvLow_4_8_1_1_1_ii_w0_3 ++ lg00AdvLow_4_8_1_1_1_ii_w0_4)]

noncomputable def lg00AdvLow_4_8_1_1_2_rr : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 204, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 204, 32⟩
  target := ⟨[-19, -21], [39, 43], [57, 1], 204, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_1_1_2_rr_w0_0 ++ lg00AdvLow_4_8_1_1_2_rr_w0_1 ++ lg00AdvLow_4_8_1_1_2_rr_w0_2
      ++ lg00AdvLow_4_8_1_1_2_rr_w0_3 ++ lg00AdvLow_4_8_1_1_2_rr_w0_4)]

noncomputable def lg00AdvLow_4_8_1_1_3_rr : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 211, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 211, 32⟩
  target := ⟨[-19, -23], [39, 47], [57, 1], 211, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_8_1_1_3_rr_w0_0 ++ lg00AdvLow_4_8_1_1_3_rr_w0_1 ++ lg00AdvLow_4_8_1_1_3_rr_w0_2
      ++ lg00AdvLow_4_8_1_1_3_rr_w0_3 ++ lg00AdvLow_4_8_1_1_3_rr_w0_4)]

noncomputable def lg00AdvLow_4_9_0_0_0_ii : PackedAdvice where
  la := ⟨[-6, -7], [13, 15], [43, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 195, 32⟩
  target := ⟨[-16, -16], [33, 33], [43, 1], 195, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_9_0_0_0_ii_w0_0 ++ lg00AdvLow_4_9_0_0_0_ii_w0_1 ++ lg00AdvLow_4_9_0_0_0_ii_w0_2
      ++ lg00AdvLow_4_9_0_0_0_ii_w0_3)]

noncomputable def lg00AdvLow_4_9_0_0_1_ii : PackedAdvice where
  la := ⟨[-6, -8], [13, 17], [45, 1], 196, 32⟩
  lb := ⟨[-13, -14], [27, 29], [45, 1], 196, 32⟩
  target := ⟨[-15, -18], [31, 37], [45, 1], 196, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_9_0_0_1_ii_w0_0 ++ lg00AdvLow_4_9_0_0_1_ii_w0_1 ++ lg00AdvLow_4_9_0_0_1_ii_w0_2
      ++ lg00AdvLow_4_9_0_0_1_ii_w0_3)]

noncomputable def lg00AdvLow_4_9_0_0_2_rr : PackedAdvice where
  la := ⟨[-12, -11], [25, 23], [51, 1], 210, 32⟩
  lb := ⟨[-14, -14], [29, 29], [51, 1], 210, 32⟩
  target := ⟨[-17, -18], [35, 37], [51, 1], 210, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_9_0_0_2_rr_w0_0 ++ lg00AdvLow_4_9_0_0_2_rr_w0_1 ++ lg00AdvLow_4_9_0_0_2_rr_w0_2
      ++ lg00AdvLow_4_9_0_0_2_rr_w0_3)]

noncomputable def lg00AdvLow_4_9_0_0_3_rr : PackedAdvice where
  la := ⟨[-9, -14], [19, 29], [57, 1], 203, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 203, 32⟩
  target := ⟨[-17, -21], [35, 43], [57, 1], 203, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_9_0_0_3_rr_w0_0 ++ lg00AdvLow_4_9_0_0_3_rr_w0_1 ++ lg00AdvLow_4_9_0_0_3_rr_w0_2
      ++ lg00AdvLow_4_9_0_0_3_rr_w0_3 ++ lg00AdvLow_4_9_0_0_3_rr_w0_4)]

noncomputable def lg00AdvLow_4_9_0_1_0_ii : PackedAdvice where
  la := ⟨[-6, -7], [13, 15], [43, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 195, 32⟩
  target := ⟨[-15, -16], [31, 33], [43, 1], 195, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_9_0_1_0_ii_w0_0 ++ lg00AdvLow_4_9_0_1_0_ii_w0_1 ++ lg00AdvLow_4_9_0_1_0_ii_w0_2
      ++ lg00AdvLow_4_9_0_1_0_ii_w0_3)]

noncomputable def lg00AdvLow_4_9_0_1_1_ii : PackedAdvice where
  la := ⟨[-6, -8], [13, 17], [45, 1], 196, 32⟩
  lb := ⟨[-13, -14], [27, 29], [45, 1], 196, 32⟩
  target := ⟨[-15, -18], [31, 37], [45, 1], 196, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_9_0_1_1_ii_w0_0 ++ lg00AdvLow_4_9_0_1_1_ii_w0_1 ++ lg00AdvLow_4_9_0_1_1_ii_w0_2
      ++ lg00AdvLow_4_9_0_1_1_ii_w0_3)]

noncomputable def lg00AdvLow_4_9_0_1_2_rr : PackedAdvice where
  la := ⟨[-12, -11], [25, 23], [51, 1], 205, 32⟩
  lb := ⟨[-13, -14], [27, 29], [51, 1], 205, 32⟩
  target := ⟨[-16, -18], [33, 37], [51, 1], 205, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_9_0_1_2_rr_w0_0 ++ lg00AdvLow_4_9_0_1_2_rr_w0_1 ++ lg00AdvLow_4_9_0_1_2_rr_w0_2
      ++ lg00AdvLow_4_9_0_1_2_rr_w0_3)]

noncomputable def lg00AdvLow_4_9_0_1_3_rr : PackedAdvice where
  la := ⟨[-9, -14], [19, 29], [57, 1], 211, 32⟩
  lb := ⟨[-13, -14], [27, 29], [57, 1], 211, 32⟩
  target := ⟨[-16, -20], [33, 41], [57, 1], 211, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_9_0_1_3_rr_w0_0 ++ lg00AdvLow_4_9_0_1_3_rr_w0_1 ++ lg00AdvLow_4_9_0_1_3_rr_w0_2
      ++ lg00AdvLow_4_9_0_1_3_rr_w0_3 ++ lg00AdvLow_4_9_0_1_3_rr_w0_4)]

noncomputable def lg00BookLow_0 : AdviceBook := [
  ([3, 0, 0, 0, 0], .packed 96 lg00AdvLow_3_0_0_0_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3,
    0, 0, 0, 1], .packed 96 lg00AdvLow_3_0_0_0_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 0,
    0, 0, 2], .packed 96 lg00AdvZero lg00AdvLow_3_0_0_0_2_ii lg00AdvZero lg00AdvZero), ([3, 0, 0,
    0, 3], .packed 96 lg00AdvZero lg00AdvLow_3_0_0_0_3_ii lg00AdvZero lg00AdvZero), ([3, 0, 0, 1,
    0], .packed 96 lg00AdvLow_3_0_0_1_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 0, 0, 1, 1],
    .packed 96 lg00AdvLow_3_0_0_1_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 0, 0, 1, 2],
    .packed 96 lg00AdvZero lg00AdvLow_3_0_0_1_2_ii lg00AdvZero lg00AdvZero), ([3, 0, 0, 1, 3],
    .packed 96 lg00AdvZero lg00AdvLow_3_0_0_1_3_ii lg00AdvZero lg00AdvZero), ([3, 0, 1, 1, 0],
    .packed 96 lg00AdvLow_3_0_1_1_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 0, 1, 1, 1],
    .packed 96 lg00AdvLow_3_0_1_1_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 0, 1, 1, 2],
    .packed 96 lg00AdvZero lg00AdvLow_3_0_1_1_2_ii lg00AdvZero lg00AdvZero), ([3, 0, 1, 1, 3],
    .packed 96 lg00AdvZero lg00AdvLow_3_0_1_1_3_ii lg00AdvZero lg00AdvZero), ([3, 1, 0, 0, 0],
    .packed 96 lg00AdvLow_3_1_0_0_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 1, 0, 0, 1],
    .packed 96 lg00AdvLow_3_1_0_0_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 1, 0, 1, 0],
    .packed 96 lg00AdvLow_3_1_0_1_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 1, 0, 1, 1],
    .packed 96 lg00AdvLow_3_1_0_1_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 1, 1, 0, 0],
    .packed 96 lg00AdvLow_3_1_1_0_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 1, 1, 0, 1],
    .packed 96 lg00AdvLow_3_1_1_0_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 1, 1, 1, 0],
    .packed 96 lg00AdvLow_3_1_1_1_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 1, 1, 1, 1],
    .packed 96 lg00AdvLow_3_1_1_1_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_0_0_ir), ([1, 0, 1], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvLow_1_0_1_ir), ([0, 46], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_46_ri lg00AdvZero), ([0, 48], .packed 96 lg00AdvLow_0_48_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 66], .packed 96 lg00AdvLow_0_66_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 1, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_1_0_ir),
    ([1, 1, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_1_1_ir), ([0, 146],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_146_ri lg00AdvZero), ([0, 147], .packed 96
    lg00AdvLow_0_147_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 148], .packed 96
    lg00AdvLow_0_148_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 149], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_149_ri lg00AdvZero), ([0, 150], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_150_ri lg00AdvZero), ([0, 179], .packed 96 lg00AdvLow_0_179_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 186], .packed 96 lg00AdvLow_0_186_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 187], .packed 96 lg00AdvLow_0_187_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([1, 2, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_2_0_ir), ([1, 2, 1],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_2_1_ir), ([0, 310], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_0_310_ri lg00AdvZero), ([0, 311], .packed 96
    lg00AdvLow_0_311_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 312], .packed 96
    lg00AdvLow_0_312_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 313], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_313_ri lg00AdvZero), ([0, 314], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_314_ri lg00AdvZero), ([0, 315], .packed 96 lg00AdvLow_0_315_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([1, 11, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_11_0_ir), ([1, 11, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_11_1_ir), ([0, 381], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_381_ri
    lg00AdvZero), ([0, 383], .packed 96 lg00AdvLow_0_383_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([0, 405], .packed 96 lg00AdvLow_0_405_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 10, 0],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_10_0_ir), ([1, 10, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_10_1_ir), ([1, 12, 0], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvLow_1_12_0_ir), ([1, 12, 1], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvLow_1_12_1_ir), ([0, 744], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_744_ri lg00AdvZero), ([0, 745], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_745_ri lg00AdvZero), ([0, 746], .packed 96 lg00AdvLow_0_746_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 747], .packed 96 lg00AdvLow_0_747_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 748], .packed 96 lg00AdvLow_0_748_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([0, 749], .packed 96 lg00AdvLow_0_749_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 750],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_750_ri lg00AdvZero), ([0, 751], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_0_751_ri lg00AdvZero), ([0, 752], .packed 96
    lg00AdvLow_0_752_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 753], .packed 96
    lg00AdvLow_0_753_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 754], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_754_ri lg00AdvZero), ([0, 755], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_755_ri lg00AdvZero), ([0, 756], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_756_ri lg00AdvZero), ([0, 757], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_757_ri lg00AdvZero), ([0, 759], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_759_ri lg00AdvZero), ([0, 760], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_760_ri lg00AdvZero), ([0, 842], .packed 96 lg00AdvLow_0_842_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 849], .packed 96 lg00AdvLow_0_849_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 851], .packed 96 lg00AdvLow_0_851_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([1, 9, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_9_0_ir), ([1, 9, 1],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_9_1_ir), ([1, 13, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_13_0_ir), ([1, 13, 1], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvLow_1_13_1_ir), ([0, 1501], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_1501_ri lg00AdvZero), ([0, 1502], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_1502_ri lg00AdvZero), ([0, 1503], .packed 96 lg00AdvLow_0_1503_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 1504], .packed 96 lg00AdvLow_0_1504_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1505], .packed 96 lg00AdvLow_0_1505_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([0, 1506], .packed 96 lg00AdvLow_0_1506_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 1507],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_1507_ri lg00AdvZero), ([0, 1508], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_0_1508_ri lg00AdvZero), ([0, 1509], .packed 96
    lg00AdvLow_0_1509_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 1510], .packed 96
    lg00AdvLow_0_1510_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 1511], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_1511_ri lg00AdvZero), ([0, 1512], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_1512_ri lg00AdvZero), ([0, 1513], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_1513_ri lg00AdvZero), ([0, 1514], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_1514_ri lg00AdvZero), ([0, 1515], .packed 96 lg00AdvLow_0_1515_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 1516], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_1516_ri
    lg00AdvZero), ([0, 1517], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_1517_ri lg00AdvZero),
    ([0, 1518], .packed 96 lg00AdvLow_0_1518_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 1519],
    .packed 96 lg00AdvLow_0_1519_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 1650], .packed 96
    lg00AdvLow_0_1650_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 19, 0], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvLow_1_19_0_ir), ([1, 19, 1], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvLow_1_19_1_ir), ([0, 1730], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_1730_ri lg00AdvZero), ([0, 1731], .packed 96 lg00AdvLow_0_1731_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 1732], .packed 96 lg00AdvLow_0_1732_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1733], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_1733_ri lg00AdvZero),
    ([0, 1734], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_1734_ri lg00AdvZero), ([0, 1763],
    .packed 96 lg00AdvLow_0_1763_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 1777], .packed 96
    lg00AdvLow_0_1777_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 1778], .packed 96
    lg00AdvLow_0_1778_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 18, 0], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvLow_1_18_0_ir), ([1, 18, 1], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvLow_1_18_1_ir), ([1, 20, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_20_0_ir), ([1, 20, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_20_1_ir), ([0, 2429], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_2429_ri
    lg00AdvZero), ([0, 2430], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_2430_ri lg00AdvZero),
    ([0, 2431], .packed 96 lg00AdvLow_0_2431_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2432],
    .packed 96 lg00AdvLow_0_2432_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2433], .packed 96
    lg00AdvLow_0_2433_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2434], .packed 96
    lg00AdvLow_0_2434_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2435], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_2435_ri lg00AdvZero), ([0, 2436], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_2436_ri lg00AdvZero), ([0, 2437], .packed 96 lg00AdvLow_0_2437_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 2438], .packed 96 lg00AdvLow_0_2438_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2439], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_2439_ri lg00AdvZero)]


end KAM.LG00Cert
