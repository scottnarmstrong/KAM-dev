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

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

def lg00AdvLow_4_7_1_1_3_rr : PackedAdvice where
  la := ⟨[-10, -14], [21, 29], [57, 1], 211, 32⟩
  lb := ⟨[-13, -14], [27, 29], [57, 1], 211, 32⟩
  target := ⟨[-17, -22], [35, 45], [57, 1], 211, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_1_1_3_rr_w0_0 ++ lg00AdvLow_4_7_1_1_3_rr_w0_1 ++ lg00AdvLow_4_7_1_1_3_rr_w0_2
      ++ lg00AdvLow_4_7_1_1_3_rr_w0_3 ++ lg00AdvLow_4_7_1_1_3_rr_w0_4)]

def lg00AdvLow_4_7_2_0_0_ri : PackedAdvice where
  la := ⟨[-7, -7], [15, 15], [43, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 195, 32⟩
  target := ⟨[-16, -16], [33, 33], [43, 1], 195, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_2_0_0_ri_w0_0 ++ lg00AdvLow_4_7_2_0_0_ri_w0_1 ++ lg00AdvLow_4_7_2_0_0_ri_w0_2
      ++ lg00AdvLow_4_7_2_0_0_ri_w0_3)]

def lg00AdvLow_4_7_2_0_1_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 195, 32⟩
  lb := ⟨[-13, -14], [27, 29], [45, 1], 195, 32⟩
  target := ⟨[-16, -18], [33, 37], [45, 1], 195, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_2_0_1_ri_w0_0 ++ lg00AdvLow_4_7_2_0_1_ri_w0_1 ++ lg00AdvLow_4_7_2_0_1_ri_w0_2
      ++ lg00AdvLow_4_7_2_0_1_ri_w0_3)]

def lg00AdvLow_4_7_2_0_2_ir : PackedAdvice where
  la := ⟨[-10, -12], [23, 24], [52, 1], 203, 32⟩
  lb := ⟨[-14, -14], [29, 29], [52, 1], 203, 32⟩
  target := ⟨[-17, -18], [35, 37], [52, 1], 203, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_7_2_0_2_ir_w0_0 ++ lg00AdvLow_4_7_2_0_2_ir_w0_1 ++ lg00AdvLow_4_7_2_0_2_ir_w0_2
      ++ lg00AdvLow_4_7_2_0_2_ir_w0_3)]

def lg00AdvLow_4_7_2_0_3_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 198, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 198, 32⟩
  target := ⟨[-17, -20], [35, 41], [49, 1], 198, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_2_0_3_ir_w0_0 ++ lg00AdvLow_4_7_2_0_3_ir_w0_1 ++ lg00AdvLow_4_7_2_0_3_ir_w0_2
      ++ lg00AdvLow_4_7_2_0_3_ir_w0_3)]

def lg00AdvLow_4_7_2_1_0_ri : PackedAdvice where
  la := ⟨[-7, -7], [15, 15], [43, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 195, 32⟩
  target := ⟨[-16, -16], [33, 33], [43, 1], 195, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_2_1_0_ri_w0_0 ++ lg00AdvLow_4_7_2_1_0_ri_w0_1 ++ lg00AdvLow_4_7_2_1_0_ri_w0_2
      ++ lg00AdvLow_4_7_2_1_0_ri_w0_3)]

def lg00AdvLow_4_7_2_1_1_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 195, 32⟩
  lb := ⟨[-13, -14], [27, 29], [45, 1], 195, 32⟩
  target := ⟨[-15, -17], [31, 35], [45, 1], 195, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_7_2_1_1_ri_w0_0 ++ lg00AdvLow_4_7_2_1_1_ri_w0_1 ++ lg00AdvLow_4_7_2_1_1_ri_w0_2
      ++ lg00AdvLow_4_7_2_1_1_ri_w0_3)]

def lg00AdvLow_4_7_2_1_2_ir : PackedAdvice where
  la := ⟨[-10, -12], [23, 24], [52, 1], 199, 32⟩
  lb := ⟨[-13, -14], [27, 29], [52, 1], 199, 32⟩
  target := ⟨[-17, -17], [35, 35], [52, 1], 199, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_2_1_2_ir_w0_0 ++ lg00AdvLow_4_7_2_1_2_ir_w0_1 ++ lg00AdvLow_4_7_2_1_2_ir_w0_2
      ++ lg00AdvLow_4_7_2_1_2_ir_w0_3)]

def lg00AdvLow_4_7_2_1_3_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 205, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 205, 32⟩
  target := ⟨[-16, -20], [33, 41], [49, 1], 205, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_7_2_1_3_ir_w0_0 ++ lg00AdvLow_4_7_2_1_3_ir_w0_1 ++ lg00AdvLow_4_7_2_1_3_ir_w0_2
      ++ lg00AdvLow_4_7_2_1_3_ir_w0_3)]

def lg00AdvLow_4_7_3_0_0_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 195, 32⟩
  target := ⟨[-16, -18], [33, 37], [45, 1], 195, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_3_0_0_ri_w0_0 ++ lg00AdvLow_4_7_3_0_0_ri_w0_1 ++ lg00AdvLow_4_7_3_0_0_ri_w0_2
      ++ lg00AdvLow_4_7_3_0_0_ri_w0_3)]

def lg00AdvLow_4_7_3_0_1_ri : PackedAdvice where
  la := ⟨[-6, -9], [13, 19], [47, 1], 197, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 197, 32⟩
  target := ⟨[-15, -19], [31, 39], [47, 1], 197, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_7_3_0_1_ri_w0_0 ++ lg00AdvLow_4_7_3_0_1_ri_w0_1 ++ lg00AdvLow_4_7_3_0_1_ri_w0_2
      ++ lg00AdvLow_4_7_3_0_1_ri_w0_3)]

def lg00AdvLow_4_7_3_0_2_ir : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 204, 32⟩
  lb := ⟨[-14, -14], [29, 29], [47, 1], 204, 32⟩
  target := ⟨[-16, -18], [33, 37], [47, 1], 204, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_3_0_2_ir_w0_0 ++ lg00AdvLow_4_7_3_0_2_ir_w0_1 ++ lg00AdvLow_4_7_3_0_2_ir_w0_2
      ++ lg00AdvLow_4_7_3_0_2_ir_w0_3)]

def lg00AdvLow_4_7_3_0_3_ir : PackedAdvice where
  la := ⟨[-8, -13], [18, 28], [56, 1], 198, 32⟩
  lb := ⟨[-14, -14], [29, 29], [56, 1], 198, 32⟩
  target := ⟨[-17, -21], [35, 43], [56, 1], 198, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_3_0_3_ir_w0_0 ++ lg00AdvLow_4_7_3_0_3_ir_w0_1 ++ lg00AdvLow_4_7_3_0_3_ir_w0_2
      ++ lg00AdvLow_4_7_3_0_3_ir_w0_3)]

def lg00AdvLow_4_7_3_1_0_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 195, 32⟩
  target := ⟨[-16, -17], [33, 35], [45, 1], 195, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_3_1_0_ri_w0_0 ++ lg00AdvLow_4_7_3_1_0_ri_w0_1 ++ lg00AdvLow_4_7_3_1_0_ri_w0_2
      ++ lg00AdvLow_4_7_3_1_0_ri_w0_3)]

def lg00AdvLow_4_7_3_1_1_ri : PackedAdvice where
  la := ⟨[-6, -9], [13, 19], [47, 1], 197, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 197, 32⟩
  target := ⟨[-15, -19], [31, 39], [47, 1], 197, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_3_1_1_ri_w0_0 ++ lg00AdvLow_4_7_3_1_1_ri_w0_1 ++ lg00AdvLow_4_7_3_1_1_ri_w0_2
      ++ lg00AdvLow_4_7_3_1_1_ri_w0_3)]

def lg00AdvLow_4_7_3_1_2_ir : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 199, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 199, 32⟩
  target := ⟨[-16, -18], [33, 37], [47, 1], 199, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_3_1_2_ir_w0_0 ++ lg00AdvLow_4_7_3_1_2_ir_w0_1 ++ lg00AdvLow_4_7_3_1_2_ir_w0_2
      ++ lg00AdvLow_4_7_3_1_2_ir_w0_3)]

def lg00AdvLow_4_7_3_1_3_ir : PackedAdvice where
  la := ⟨[-8, -13], [18, 28], [56, 1], 206, 32⟩
  lb := ⟨[-13, -14], [27, 29], [56, 1], 206, 32⟩
  target := ⟨[-17, -21], [35, 43], [56, 1], 206, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_3_1_3_ir_w0_0 ++ lg00AdvLow_4_7_3_1_3_ir_w0_1 ++ lg00AdvLow_4_7_3_1_3_ir_w0_2
      ++ lg00AdvLow_4_7_3_1_3_ir_w0_3)]

def lg00AdvLow_4_8_0_0_0_ii : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  target := ⟨[-20, -20], [41, 41], [57, 1], 197, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_0_0_0_ii_w0_0 ++ lg00AdvLow_4_8_0_0_0_ii_w0_1 ++ lg00AdvLow_4_8_0_0_0_ii_w0_2
      ++ lg00AdvLow_4_8_0_0_0_ii_w0_3 ++ lg00AdvLow_4_8_0_0_0_ii_w0_4)]

def lg00AdvLow_4_8_0_0_1_ii : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  target := ⟨[-19, -22], [39, 45], [57, 1], 197, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_0_0_1_ii_w0_0 ++ lg00AdvLow_4_8_0_0_1_ii_w0_1 ++ lg00AdvLow_4_8_0_0_1_ii_w0_2
      ++ lg00AdvLow_4_8_0_0_1_ii_w0_3 ++ lg00AdvLow_4_8_0_0_1_ii_w0_4)]

def lg00AdvLow_4_8_0_0_2_rr : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 207, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 207, 32⟩
  target := ⟨[-20, -21], [41, 43], [57, 1], 207, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_0_0_2_rr_w0_0 ++ lg00AdvLow_4_8_0_0_2_rr_w0_1 ++ lg00AdvLow_4_8_0_0_2_rr_w0_2
      ++ lg00AdvLow_4_8_0_0_2_rr_w0_3 ++ lg00AdvLow_4_8_0_0_2_rr_w0_4)]

def lg00AdvLow_4_8_0_0_3_rr : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 201, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 201, 32⟩
  target := ⟨[-20, -22], [41, 45], [57, 1], 201, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_0_0_3_rr_w0_0 ++ lg00AdvLow_4_8_0_0_3_rr_w0_1 ++ lg00AdvLow_4_8_0_0_3_rr_w0_2
      ++ lg00AdvLow_4_8_0_0_3_rr_w0_3 ++ lg00AdvLow_4_8_0_0_3_rr_w0_4)]

def lg00AdvLow_4_8_0_1_0_ii : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  target := ⟨[-20, -21], [41, 43], [57, 1], 200, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_8_0_1_0_ii_w0_0 ++ lg00AdvLow_4_8_0_1_0_ii_w0_1 ++ lg00AdvLow_4_8_0_1_0_ii_w0_2
      ++ lg00AdvLow_4_8_0_1_0_ii_w0_3 ++ lg00AdvLow_4_8_0_1_0_ii_w0_4)]

def lg00AdvLow_4_8_0_1_1_ii : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  target := ⟨[-19, -22], [39, 45], [57, 1], 200, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_8_0_1_1_ii_w0_0 ++ lg00AdvLow_4_8_0_1_1_ii_w0_1 ++ lg00AdvLow_4_8_0_1_1_ii_w0_2
      ++ lg00AdvLow_4_8_0_1_1_ii_w0_3 ++ lg00AdvLow_4_8_0_1_1_ii_w0_4)]

def lg00AdvLow_4_8_0_1_2_rr : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 208, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 208, 32⟩
  target := ⟨[-20, -21], [41, 43], [57, 1], 208, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_0_1_2_rr_w0_0 ++ lg00AdvLow_4_8_0_1_2_rr_w0_1 ++ lg00AdvLow_4_8_0_1_2_rr_w0_2
      ++ lg00AdvLow_4_8_0_1_2_rr_w0_3 ++ lg00AdvLow_4_8_0_1_2_rr_w0_4)]

def lg00AdvLow_4_8_0_1_3_rr : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 204, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 204, 32⟩
  target := ⟨[-19, -23], [39, 47], [57, 1], 204, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_8_0_1_3_rr_w0_0 ++ lg00AdvLow_4_8_0_1_3_rr_w0_1 ++ lg00AdvLow_4_8_0_1_3_rr_w0_2
      ++ lg00AdvLow_4_8_0_1_3_rr_w0_3 ++ lg00AdvLow_4_8_0_1_3_rr_w0_4)]

def lg00AdvLow_4_8_1_0_0_ii : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  target := ⟨[-20, -20], [41, 41], [57, 1], 197, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_1_0_0_ii_w0_0 ++ lg00AdvLow_4_8_1_0_0_ii_w0_1 ++ lg00AdvLow_4_8_1_0_0_ii_w0_2
      ++ lg00AdvLow_4_8_1_0_0_ii_w0_3 ++ lg00AdvLow_4_8_1_0_0_ii_w0_4)]

def lg00AdvLow_4_8_1_0_1_ii : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 197, 32⟩
  target := ⟨[-19, -21], [39, 43], [57, 1], 197, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_1_0_1_ii_w0_0 ++ lg00AdvLow_4_8_1_0_1_ii_w0_1 ++ lg00AdvLow_4_8_1_0_1_ii_w0_2
      ++ lg00AdvLow_4_8_1_0_1_ii_w0_3 ++ lg00AdvLow_4_8_1_0_1_ii_w0_4)]

def lg00AdvLow_4_8_1_0_2_rr : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 202, 32⟩
  target := ⟨[-20, -21], [41, 43], [57, 1], 202, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_8_1_0_2_rr_w0_0 ++ lg00AdvLow_4_8_1_0_2_rr_w0_1 ++ lg00AdvLow_4_8_1_0_2_rr_w0_2
      ++ lg00AdvLow_4_8_1_0_2_rr_w0_3 ++ lg00AdvLow_4_8_1_0_2_rr_w0_4)]

def lg00AdvLow_4_8_1_0_3_rr : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 208, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 208, 32⟩
  target := ⟨[-19, -23], [39, 47], [57, 1], 208, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_8_1_0_3_rr_w0_0 ++ lg00AdvLow_4_8_1_0_3_rr_w0_1 ++ lg00AdvLow_4_8_1_0_3_rr_w0_2
      ++ lg00AdvLow_4_8_1_0_3_rr_w0_3 ++ lg00AdvLow_4_8_1_0_3_rr_w0_4)]

def lg00AdvLow_4_8_1_1_0_ii : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  target := ⟨[-19, -21], [39, 43], [57, 1], 200, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_8_1_1_0_ii_w0_0 ++ lg00AdvLow_4_8_1_1_0_ii_w0_1 ++ lg00AdvLow_4_8_1_1_0_ii_w0_2
      ++ lg00AdvLow_4_8_1_1_0_ii_w0_3 ++ lg00AdvLow_4_8_1_1_0_ii_w0_4)]

def lg00AdvLow_4_8_1_1_1_ii : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 200, 32⟩
  target := ⟨[-18, -22], [37, 45], [57, 1], 200, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_1_1_1_ii_w0_0 ++ lg00AdvLow_4_8_1_1_1_ii_w0_1 ++ lg00AdvLow_4_8_1_1_1_ii_w0_2
      ++ lg00AdvLow_4_8_1_1_1_ii_w0_3 ++ lg00AdvLow_4_8_1_1_1_ii_w0_4)]

def lg00AdvLow_4_8_1_1_2_rr : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 204, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 204, 32⟩
  target := ⟨[-19, -21], [39, 43], [57, 1], 204, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_8_1_1_2_rr_w0_0 ++ lg00AdvLow_4_8_1_1_2_rr_w0_1 ++ lg00AdvLow_4_8_1_1_2_rr_w0_2
      ++ lg00AdvLow_4_8_1_1_2_rr_w0_3 ++ lg00AdvLow_4_8_1_1_2_rr_w0_4)]

def lg00AdvLow_4_8_1_1_3_rr : PackedAdvice where
  la := ⟨[-13, -14], [27, 29], [57, 1], 211, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 211, 32⟩
  target := ⟨[-19, -23], [39, 47], [57, 1], 211, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_8_1_1_3_rr_w0_0 ++ lg00AdvLow_4_8_1_1_3_rr_w0_1 ++ lg00AdvLow_4_8_1_1_3_rr_w0_2
      ++ lg00AdvLow_4_8_1_1_3_rr_w0_3 ++ lg00AdvLow_4_8_1_1_3_rr_w0_4)]

def lg00AdvLow_4_9_0_0_0_ii : PackedAdvice where
  la := ⟨[-6, -7], [13, 15], [43, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 195, 32⟩
  target := ⟨[-16, -16], [33, 33], [43, 1], 195, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_9_0_0_0_ii_w0_0 ++ lg00AdvLow_4_9_0_0_0_ii_w0_1 ++ lg00AdvLow_4_9_0_0_0_ii_w0_2
      ++ lg00AdvLow_4_9_0_0_0_ii_w0_3)]

def lg00AdvLow_4_9_0_0_1_ii : PackedAdvice where
  la := ⟨[-6, -8], [13, 17], [45, 1], 196, 32⟩
  lb := ⟨[-13, -14], [27, 29], [45, 1], 196, 32⟩
  target := ⟨[-15, -18], [31, 37], [45, 1], 196, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_9_0_0_1_ii_w0_0 ++ lg00AdvLow_4_9_0_0_1_ii_w0_1 ++ lg00AdvLow_4_9_0_0_1_ii_w0_2
      ++ lg00AdvLow_4_9_0_0_1_ii_w0_3)]

def lg00AdvLow_4_9_0_0_2_rr : PackedAdvice where
  la := ⟨[-12, -11], [25, 23], [51, 1], 210, 32⟩
  lb := ⟨[-14, -14], [29, 29], [51, 1], 210, 32⟩
  target := ⟨[-17, -18], [35, 37], [51, 1], 210, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_9_0_0_2_rr_w0_0 ++ lg00AdvLow_4_9_0_0_2_rr_w0_1 ++ lg00AdvLow_4_9_0_0_2_rr_w0_2
      ++ lg00AdvLow_4_9_0_0_2_rr_w0_3)]

def lg00AdvLow_4_9_0_0_3_rr : PackedAdvice where
  la := ⟨[-9, -14], [19, 29], [57, 1], 203, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 203, 32⟩
  target := ⟨[-17, -21], [35, 43], [57, 1], 203, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_9_0_0_3_rr_w0_0 ++ lg00AdvLow_4_9_0_0_3_rr_w0_1 ++ lg00AdvLow_4_9_0_0_3_rr_w0_2
      ++ lg00AdvLow_4_9_0_0_3_rr_w0_3 ++ lg00AdvLow_4_9_0_0_3_rr_w0_4)]

def lg00AdvLow_4_9_0_1_0_ii : PackedAdvice where
  la := ⟨[-6, -7], [13, 15], [43, 1], 195, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 195, 32⟩
  target := ⟨[-15, -16], [31, 33], [43, 1], 195, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_9_0_1_0_ii_w0_0 ++ lg00AdvLow_4_9_0_1_0_ii_w0_1 ++ lg00AdvLow_4_9_0_1_0_ii_w0_2
      ++ lg00AdvLow_4_9_0_1_0_ii_w0_3)]

def lg00AdvLow_4_9_0_1_1_ii : PackedAdvice where
  la := ⟨[-6, -8], [13, 17], [45, 1], 196, 32⟩
  lb := ⟨[-13, -14], [27, 29], [45, 1], 196, 32⟩
  target := ⟨[-15, -18], [31, 37], [45, 1], 196, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_9_0_1_1_ii_w0_0 ++ lg00AdvLow_4_9_0_1_1_ii_w0_1 ++ lg00AdvLow_4_9_0_1_1_ii_w0_2
      ++ lg00AdvLow_4_9_0_1_1_ii_w0_3)]

def lg00AdvLow_4_9_0_1_2_rr : PackedAdvice where
  la := ⟨[-12, -11], [25, 23], [51, 1], 205, 32⟩
  lb := ⟨[-13, -14], [27, 29], [51, 1], 205, 32⟩
  target := ⟨[-16, -18], [33, 37], [51, 1], 205, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_9_0_1_2_rr_w0_0 ++ lg00AdvLow_4_9_0_1_2_rr_w0_1 ++ lg00AdvLow_4_9_0_1_2_rr_w0_2
      ++ lg00AdvLow_4_9_0_1_2_rr_w0_3)]

def lg00AdvLow_4_9_0_1_3_rr : PackedAdvice where
  la := ⟨[-9, -14], [19, 29], [57, 1], 211, 32⟩
  lb := ⟨[-13, -14], [27, 29], [57, 1], 211, 32⟩
  target := ⟨[-16, -20], [33, 41], [57, 1], 211, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_9_0_1_3_rr_w0_0 ++ lg00AdvLow_4_9_0_1_3_rr_w0_1 ++ lg00AdvLow_4_9_0_1_3_rr_w0_2
      ++ lg00AdvLow_4_9_0_1_3_rr_w0_3 ++ lg00AdvLow_4_9_0_1_3_rr_w0_4)]

def lg00BookLow_0 : AdviceBook := [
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

def lg00BookLow_1 : AdviceBook := [
  ([0, 2440], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_2440_ri lg00AdvZero), ([0, 2441],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_2441_ri lg00AdvZero), ([0, 2442], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_0_2442_ri lg00AdvZero), ([0, 2443], .packed 96
    lg00AdvLow_0_2443_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2444], .packed 96
    lg00AdvLow_0_2444_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2445], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_2445_ri lg00AdvZero), ([0, 2446], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_2446_ri lg00AdvZero), ([0, 2447], .packed 96 lg00AdvLow_0_2447_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 2578], .packed 96 lg00AdvLow_0_2578_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2585], .packed 96 lg00AdvLow_0_2585_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([0, 2586], .packed 96 lg00AdvLow_0_2586_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 23, 0],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_23_0_ir), ([1, 23, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_23_1_ir), ([0, 2709], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_2709_ri lg00AdvZero), ([0, 2710], .packed 96 lg00AdvLow_0_2710_rr
    lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2711], .packed 96 lg00AdvLow_0_2711_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 2712], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_2712_ri
    lg00AdvZero), ([0, 2713], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_2713_ri lg00AdvZero),
    ([0, 2714], .packed 96 lg00AdvLow_0_2714_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 2745],
    .packed 96 lg00AdvLow_3_2745_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([2, 0], .packed 96
    lg00AdvLow_2_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2747], .packed 96
    lg00AdvLow_0_2747_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2748], .packed 96
    lg00AdvLow_0_2748_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([3, 2772], .packed 96
    lg00AdvLow_3_2772_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([2, 1], .packed 96
    lg00AdvLow_2_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2774], .packed 96
    lg00AdvLow_0_2774_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2775], .packed 96
    lg00AdvLow_0_2775_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2792], .packed 96
    lg00AdvLow_0_2792_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2793], .packed 96
    lg00AdvLow_0_2793_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2794], .packed 96
    lg00AdvLow_0_2794_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2795], .packed 96
    lg00AdvLow_0_2795_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2796], .packed 96
    lg00AdvLow_0_2796_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2797], .packed 96
    lg00AdvLow_0_2797_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2798], .packed 96
    lg00AdvLow_0_2798_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 5, 0], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvLow_1_5_0_ir), ([1, 5, 1], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvLow_1_5_1_ir), ([1, 6, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_6_0_ir), ([1, 6, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_6_1_ir), ([1, 4, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_4_0_ir), ([1, 4, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_4_1_ir), ([1, 7, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_7_0_ir), ([1, 7, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_7_1_ir), ([0, 3617], .packed 96 lg00AdvLow_0_3617_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 3618], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_3618_ri lg00AdvZero),
    ([0, 3619], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_3619_ri lg00AdvZero), ([0, 3621],
    .packed 96 lg00AdvLow_0_3621_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 3622], .packed 96
    lg00AdvLow_0_3622_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 3624], .packed 96
    lg00AdvLow_0_3624_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 3625], .packed 96
    lg00AdvLow_0_3625_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 3674], .packed 96
    lg00AdvLow_0_3674_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 3, 0], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvLow_1_3_0_ir), ([1, 3, 1], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvLow_1_3_1_ir), ([1, 8, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_8_0_ir), ([1, 8, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_8_1_ir), ([0, 4482], .packed 96 lg00AdvLow_0_4482_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 4483], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_4483_ri lg00AdvZero),
    ([0, 4484], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_4484_ri lg00AdvZero), ([0, 4485],
    .packed 96 lg00AdvLow_0_4485_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 4486], .packed 96
    lg00AdvLow_0_4486_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 4487], .packed 96
    lg00AdvLow_0_4487_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 4488], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_4488_ri lg00AdvZero), ([0, 4489], .packed 96 lg00AdvLow_0_4489_rr
    lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 4490], .packed 96 lg00AdvLow_0_4490_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 4491], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_4491_ri
    lg00AdvZero), ([0, 4492], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_4492_ri lg00AdvZero),
    ([0, 4493], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_4493_ri lg00AdvZero), ([1, 15, 0],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_15_0_ir), ([1, 15, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_1_15_1_ir), ([1, 16, 0], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvLow_1_16_0_ir), ([1, 16, 1], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvLow_1_16_1_ir), ([0, 5089], .packed 96 lg00AdvLow_0_5089_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 5090], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_5090_ri
    lg00AdvZero), ([0, 5091], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_5091_ri lg00AdvZero),
    ([0, 5093], .packed 96 lg00AdvLow_0_5093_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 5094],
    .packed 96 lg00AdvLow_0_5094_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 5096], .packed 96
    lg00AdvLow_0_5096_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 5097], .packed 96
    lg00AdvLow_0_5097_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 5150], .packed 96
    lg00AdvLow_0_5150_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 14, 0], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvLow_1_14_0_ir), ([1, 14, 1], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvLow_1_14_1_ir), ([1, 17, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_17_0_ir), ([1, 17, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_17_1_ir), ([0, 6228], .packed 96 lg00AdvLow_0_6228_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 6229], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_6229_ri lg00AdvZero),
    ([0, 6230], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_6230_ri lg00AdvZero), ([0, 6231],
    .packed 96 lg00AdvLow_0_6231_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 6232], .packed 96
    lg00AdvLow_0_6232_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 6233], .packed 96
    lg00AdvLow_0_6233_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 6234], .packed 96
    lg00AdvLow_0_6234_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 6235], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_6235_ri lg00AdvZero), ([0, 6236], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_6236_ri lg00AdvZero), ([0, 6237], .packed 96 lg00AdvLow_0_6237_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 6238], .packed 96 lg00AdvLow_0_6238_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 6239], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_6239_ri lg00AdvZero),
    ([0, 6240], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_6240_ri lg00AdvZero), ([0, 6241],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_6241_ri lg00AdvZero), ([0, 6242], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_0_6242_ri lg00AdvZero), ([0, 6244], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_6244_ri lg00AdvZero), ([0, 6245], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_6245_ri lg00AdvZero), ([0, 6350], .packed 96 lg00AdvLow_0_6350_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([1, 21, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_21_0_ir), ([1, 21, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_21_1_ir), ([1, 22, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_22_0_ir), ([1, 22, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvLow_1_22_1_ir), ([0, 7158], .packed 96 lg00AdvLow_0_7158_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 7159], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_7159_ri lg00AdvZero),
    ([0, 7160], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_7160_ri lg00AdvZero), ([0, 7161],
    .packed 96 lg00AdvLow_0_7161_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7162], .packed 96
    lg00AdvLow_0_7162_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7163], .packed 96
    lg00AdvLow_0_7163_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7164], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_7164_ri lg00AdvZero), ([0, 7165], .packed 96 lg00AdvLow_0_7165_rr
    lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7166], .packed 96 lg00AdvLow_0_7166_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 7167], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_7167_ri
    lg00AdvZero), ([0, 7168], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_7168_ri lg00AdvZero),
    ([0, 7169], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_7169_ri lg00AdvZero), ([0, 7230],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_7230_ri lg00AdvZero), ([0, 7231], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_0_7231_ri lg00AdvZero), ([0, 7232], .packed 96
    lg00AdvLow_0_7232_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7233], .packed 96
    lg00AdvLow_0_7233_rr lg00AdvZero lg00AdvZero lg00AdvZero)]

def lg00BookLow_2 : AdviceBook := [
  ([0, 7235], .packed 96 lg00AdvLow_0_7235_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7236],
    .packed 96 lg00AdvLow_0_7236_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7238], .packed 96
    lg00AdvLow_0_7238_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7239], .packed 96
    lg00AdvLow_0_7239_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7240], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_7240_ri lg00AdvZero), ([0, 7241], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_7241_ri lg00AdvZero), ([0, 7243], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_7243_ri lg00AdvZero), ([0, 7244], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_7244_ri lg00AdvZero), ([0, 7246], .packed 96 lg00AdvLow_0_7246_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 7247], .packed 96 lg00AdvLow_0_7247_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 7248], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_7248_ri lg00AdvZero),
    ([0, 7249], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_7249_ri lg00AdvZero), ([0, 7251],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_0_7251_ri lg00AdvZero), ([0, 7252], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_0_7252_ri lg00AdvZero), ([0, 7254], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_7254_ri lg00AdvZero), ([0, 7255], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_7255_ri lg00AdvZero), ([0, 7257], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_7257_ri lg00AdvZero), ([0, 7258], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_7258_ri lg00AdvZero), ([0, 7260], .packed 96 lg00AdvLow_0_7260_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 7261], .packed 96 lg00AdvLow_0_7261_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 7263], .packed 96 lg00AdvLow_0_7263_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([0, 7264], .packed 96 lg00AdvLow_0_7264_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7267],
    .packed 96 lg00AdvLow_0_7267_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7268], .packed 96
    lg00AdvLow_0_7268_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7270], .packed 96
    lg00AdvLow_0_7270_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7271], .packed 96
    lg00AdvLow_0_7271_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7274], .packed 96 lg00AdvZero
    lg00AdvZero lg00AdvLow_0_7274_ri lg00AdvZero), ([0, 7275], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_7275_ri lg00AdvZero), ([0, 7277], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_7277_ri lg00AdvZero), ([0, 7278], .packed 96 lg00AdvZero lg00AdvZero
    lg00AdvLow_0_7278_ri lg00AdvZero), ([0, 7280], .packed 96 lg00AdvLow_0_7280_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 7281], .packed 96 lg00AdvLow_0_7281_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 7283], .packed 96 lg00AdvLow_0_7283_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([0, 7284], .packed 96 lg00AdvLow_0_7284_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7287],
    .packed 96 lg00AdvLow_0_7287_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7288], .packed 96
    lg00AdvLow_0_7288_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7290], .packed 96
    lg00AdvLow_0_7290_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7291], .packed 96
    lg00AdvLow_0_7291_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 0, 0, 0, 0], .packed 96
    lg00AdvLow_4_0_0_0_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 0, 0, 0, 1], .packed 96
    lg00AdvLow_4_0_0_0_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 0, 0, 1, 0], .packed 96
    lg00AdvLow_4_0_0_1_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 0, 0, 1, 1], .packed 96
    lg00AdvLow_4_0_0_1_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 0, 1, 0, 0], .packed 96
    lg00AdvLow_4_0_1_0_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 0, 1, 0, 1], .packed 96
    lg00AdvLow_4_0_1_0_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 0, 1, 1, 0], .packed 96
    lg00AdvLow_4_0_1_1_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 0, 1, 1, 1], .packed 96
    lg00AdvLow_4_0_1_1_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 0, 2, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_0_2_0_0_ir), ([4, 0, 2, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_0_2_0_1_ir), ([4, 0, 2, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_0_2_1_0_ir), ([4, 0, 2, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_0_2_1_1_ir), ([4, 0, 3, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_0_3_0_0_ir), ([4, 0, 3, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_0_3_0_1_ir), ([4, 0, 3, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_0_3_1_0_ir), ([4, 0, 3, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_0_3_1_1_ir), ([4, 1, 0, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_1_0_0_0_ir), ([4, 1, 0, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_1_0_0_1_ir), ([4, 1, 0, 0, 2], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_1_0_0_2_ri lg00AdvZero), ([4, 1, 0, 0, 3], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_1_0_0_3_ri lg00AdvZero), ([4, 1, 0, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_1_0_1_0_ir), ([4, 1, 0, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_1_0_1_1_ir), ([4, 1, 0, 1, 2], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_1_0_1_2_ri lg00AdvZero), ([4, 1, 0, 1, 3], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_1_0_1_3_ri lg00AdvZero), ([4, 1, 1, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_1_1_0_0_ir), ([4, 1, 1, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_1_1_0_1_ir), ([4, 1, 1, 0, 2], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_1_1_0_2_ri lg00AdvZero), ([4, 1, 1, 0, 3], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_1_1_0_3_ri lg00AdvZero), ([4, 1, 1, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_1_1_1_0_ir), ([4, 1, 1, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_1_1_1_1_ir), ([4, 1, 1, 1, 2], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_1_1_1_2_ri lg00AdvZero), ([4, 1, 1, 1, 3], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_1_1_1_3_ri lg00AdvZero), ([4, 2, 0, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_2_0_0_0_ri lg00AdvZero), ([4, 2, 0, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_2_0_0_1_ri lg00AdvZero), ([4, 2, 0, 0, 2], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_2_0_0_2_ir), ([4, 2, 0, 0, 3], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_2_0_0_3_ir), ([4, 2, 0, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_2_0_1_0_ri lg00AdvZero), ([4, 2, 0, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_2_0_1_1_ri lg00AdvZero), ([4, 2, 0, 1, 2], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_2_0_1_2_ir), ([4, 2, 0, 1, 3], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_2_0_1_3_ir), ([4, 2, 1, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_2_1_0_0_ri lg00AdvZero), ([4, 2, 1, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_2_1_0_1_ri lg00AdvZero), ([4, 2, 1, 0, 2], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_2_1_0_2_ir), ([4, 2, 1, 0, 3], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_2_1_0_3_ir), ([4, 2, 1, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_2_1_1_0_ri lg00AdvZero), ([4, 2, 1, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_2_1_1_1_ri lg00AdvZero), ([4, 2, 1, 1, 2], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_2_1_1_2_ir), ([4, 2, 1, 1, 3], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_2_1_1_3_ir), ([4, 3, 0, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_3_0_0_0_ri lg00AdvZero), ([4, 3, 0, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_3_0_0_1_ri lg00AdvZero), ([4, 3, 0, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_3_0_1_0_ri lg00AdvZero), ([4, 3, 0, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_3_0_1_1_ri lg00AdvZero), ([4, 3, 1, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_3_1_0_0_ri lg00AdvZero), ([4, 3, 1, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_3_1_0_1_ri lg00AdvZero), ([4, 3, 1, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_3_1_1_0_ri lg00AdvZero), ([4, 3, 1, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_3_1_1_1_ri lg00AdvZero), ([4, 4, 0, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_4_0_0_0_ir), ([4, 4, 0, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_4_0_0_1_ir), ([4, 4, 0, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_4_0_1_0_ir), ([4, 4, 0, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_4_0_1_1_ir), ([4, 4, 1, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_4_1_0_0_ir), ([4, 4, 1, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_4_1_0_1_ir), ([4, 4, 1, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_4_1_1_0_ir), ([4, 4, 1, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_4_1_1_1_ir), ([4, 5, 0, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_5_0_0_0_ir), ([4, 5, 0, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_5_0_0_1_ir), ([4, 5, 0, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_5_0_1_0_ir), ([4, 5, 0, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_5_0_1_1_ir), ([4, 5, 1, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_5_1_0_0_ir), ([4, 5, 1, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_5_1_0_1_ir), ([4, 5, 1, 1, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_5_1_1_0_ir), ([4, 5, 1, 1, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_5_1_1_1_ir), ([4, 5, 2, 0, 0], .packed 96
    lg00AdvLow_4_5_2_0_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 5, 2, 0, 1], .packed 96
    lg00AdvLow_4_5_2_0_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 5, 2, 1, 0], .packed 96
    lg00AdvLow_4_5_2_1_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 5, 2, 1, 1], .packed 96
    lg00AdvLow_4_5_2_1_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 5, 3, 0, 0], .packed 96
    lg00AdvLow_4_5_3_0_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 5, 3, 0, 1], .packed 96
    lg00AdvLow_4_5_3_0_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 5, 3, 1, 0], .packed 96
    lg00AdvLow_4_5_3_1_0_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 5, 3, 1, 1], .packed 96
    lg00AdvLow_4_5_3_1_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 6, 0, 0, 0], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_6_0_0_0_ri lg00AdvZero), ([4, 6, 0, 0, 1], .packed 96
    lg00AdvZero lg00AdvZero lg00AdvLow_4_6_0_0_1_ri lg00AdvZero)]

def lg00BookLow_3 : AdviceBook := [
  ([4, 6, 0, 1, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_6_0_1_0_ri lg00AdvZero), ([4,
    6, 0, 1, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_6_0_1_1_ri lg00AdvZero), ([4, 6,
    1, 0, 0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_6_1_0_0_ri lg00AdvZero), ([4, 6, 1,
    0, 1], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_6_1_0_1_ri lg00AdvZero), ([4, 6, 1, 1,
    0], .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_6_1_1_0_ri lg00AdvZero), ([4, 6, 1, 1, 1],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_6_1_1_1_ri lg00AdvZero), ([4, 6, 2, 0, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_6_2_0_0_ii lg00AdvZero lg00AdvZero), ([4, 6, 2, 0, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_6_2_0_1_ii lg00AdvZero lg00AdvZero), ([4, 6, 2, 1, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_6_2_1_0_ii lg00AdvZero lg00AdvZero), ([4, 6, 2, 1, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_6_2_1_1_ii lg00AdvZero lg00AdvZero), ([4, 6, 3, 0, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_6_3_0_0_ii lg00AdvZero lg00AdvZero), ([4, 6, 3, 0, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_6_3_0_1_ii lg00AdvZero lg00AdvZero), ([4, 6, 3, 1, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_6_3_1_0_ii lg00AdvZero lg00AdvZero), ([4, 6, 3, 1, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_6_3_1_1_ii lg00AdvZero lg00AdvZero), ([4, 7, 0, 0, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_7_0_0_0_ii lg00AdvZero lg00AdvZero), ([4, 7, 0, 0, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_7_0_0_1_ii lg00AdvZero lg00AdvZero), ([4, 7, 0, 0, 2],
    .packed 96 lg00AdvLow_4_7_0_0_2_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 7, 0, 0, 3],
    .packed 96 lg00AdvLow_4_7_0_0_3_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 7, 0, 1, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_7_0_1_0_ii lg00AdvZero lg00AdvZero), ([4, 7, 0, 1, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_7_0_1_1_ii lg00AdvZero lg00AdvZero), ([4, 7, 0, 1, 2],
    .packed 96 lg00AdvLow_4_7_0_1_2_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 7, 0, 1, 3],
    .packed 96 lg00AdvLow_4_7_0_1_3_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 7, 1, 0, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_7_1_0_0_ii lg00AdvZero lg00AdvZero), ([4, 7, 1, 0, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_7_1_0_1_ii lg00AdvZero lg00AdvZero), ([4, 7, 1, 0, 2],
    .packed 96 lg00AdvLow_4_7_1_0_2_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 7, 1, 0, 3],
    .packed 96 lg00AdvLow_4_7_1_0_3_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 7, 1, 1, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_7_1_1_0_ii lg00AdvZero lg00AdvZero), ([4, 7, 1, 1, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_7_1_1_1_ii lg00AdvZero lg00AdvZero), ([4, 7, 1, 1, 2],
    .packed 96 lg00AdvLow_4_7_1_1_2_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 7, 1, 1, 3],
    .packed 96 lg00AdvLow_4_7_1_1_3_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 7, 2, 0, 0],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_7_2_0_0_ri lg00AdvZero), ([4, 7, 2, 0, 1],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_7_2_0_1_ri lg00AdvZero), ([4, 7, 2, 0, 2],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_7_2_0_2_ir), ([4, 7, 2, 0, 3],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_7_2_0_3_ir), ([4, 7, 2, 1, 0],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_7_2_1_0_ri lg00AdvZero), ([4, 7, 2, 1, 1],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_7_2_1_1_ri lg00AdvZero), ([4, 7, 2, 1, 2],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_7_2_1_2_ir), ([4, 7, 2, 1, 3],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_7_2_1_3_ir), ([4, 7, 3, 0, 0],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_7_3_0_0_ri lg00AdvZero), ([4, 7, 3, 0, 1],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_7_3_0_1_ri lg00AdvZero), ([4, 7, 3, 0, 2],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_7_3_0_2_ir), ([4, 7, 3, 0, 3],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_7_3_0_3_ir), ([4, 7, 3, 1, 0],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_7_3_1_0_ri lg00AdvZero), ([4, 7, 3, 1, 1],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvLow_4_7_3_1_1_ri lg00AdvZero), ([4, 7, 3, 1, 2],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_7_3_1_2_ir), ([4, 7, 3, 1, 3],
    .packed 96 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvLow_4_7_3_1_3_ir), ([4, 8, 0, 0, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_8_0_0_0_ii lg00AdvZero lg00AdvZero), ([4, 8, 0, 0, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_8_0_0_1_ii lg00AdvZero lg00AdvZero), ([4, 8, 0, 0, 2],
    .packed 96 lg00AdvLow_4_8_0_0_2_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 8, 0, 0, 3],
    .packed 96 lg00AdvLow_4_8_0_0_3_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 8, 0, 1, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_8_0_1_0_ii lg00AdvZero lg00AdvZero), ([4, 8, 0, 1, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_8_0_1_1_ii lg00AdvZero lg00AdvZero), ([4, 8, 0, 1, 2],
    .packed 96 lg00AdvLow_4_8_0_1_2_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 8, 0, 1, 3],
    .packed 96 lg00AdvLow_4_8_0_1_3_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 8, 1, 0, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_8_1_0_0_ii lg00AdvZero lg00AdvZero), ([4, 8, 1, 0, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_8_1_0_1_ii lg00AdvZero lg00AdvZero), ([4, 8, 1, 0, 2],
    .packed 96 lg00AdvLow_4_8_1_0_2_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 8, 1, 0, 3],
    .packed 96 lg00AdvLow_4_8_1_0_3_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 8, 1, 1, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_8_1_1_0_ii lg00AdvZero lg00AdvZero), ([4, 8, 1, 1, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_8_1_1_1_ii lg00AdvZero lg00AdvZero), ([4, 8, 1, 1, 2],
    .packed 96 lg00AdvLow_4_8_1_1_2_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 8, 1, 1, 3],
    .packed 96 lg00AdvLow_4_8_1_1_3_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 9, 0, 0, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_9_0_0_0_ii lg00AdvZero lg00AdvZero), ([4, 9, 0, 0, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_9_0_0_1_ii lg00AdvZero lg00AdvZero), ([4, 9, 0, 0, 2],
    .packed 96 lg00AdvLow_4_9_0_0_2_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 9, 0, 0, 3],
    .packed 96 lg00AdvLow_4_9_0_0_3_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 9, 0, 1, 0],
    .packed 96 lg00AdvZero lg00AdvLow_4_9_0_1_0_ii lg00AdvZero lg00AdvZero), ([4, 9, 0, 1, 1],
    .packed 96 lg00AdvZero lg00AdvLow_4_9_0_1_1_ii lg00AdvZero lg00AdvZero), ([4, 9, 0, 1, 2],
    .packed 96 lg00AdvLow_4_9_0_1_2_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([4, 9, 0, 1, 3],
    .packed 96 lg00AdvLow_4_9_0_1_3_rr lg00AdvZero lg00AdvZero lg00AdvZero)]


end KAM.LG00Cert
