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
public import KAM.LG00Cert.Data.B2

/-!
# LG00 advice records and books, part 3 (generated)
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

def lg00AdvLow_0_7257_ri : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [52, 1], 177, 32⟩
  lb := ⟨[-10, -12], [21, 26], [52, 1], 177, 32⟩
  target := ⟨[-8, -10], [17, 21], [52, 1], 177, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7257_ri_w0_0 ++ lg00AdvLow_0_7257_ri_w0_1 ++ lg00AdvLow_0_7257_ri_w0_2 ++
      lg00AdvLow_0_7257_ri_w0_3)]

def lg00AdvLow_0_7258_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 176, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 176, 32⟩
  target := ⟨[-8, -11], [17, 23], [55, 1], 176, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7258_ri_w0_0 ++ lg00AdvLow_0_7258_ri_w0_1 ++ lg00AdvLow_0_7258_ri_w0_2 ++
      lg00AdvLow_0_7258_ri_w0_3)]

def lg00AdvLow_0_7260_rr : PackedAdvice where
  la := ⟨[-13, -13], [27, 27], [53, 1], 178, 32⟩
  lb := ⟨[-10, -13], [21, 27], [53, 1], 178, 32⟩
  target := ⟨[-8, -10], [17, 21], [53, 1], 178, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7260_rr_w0_0 ++ lg00AdvLow_0_7260_rr_w0_1 ++ lg00AdvLow_0_7260_rr_w0_2 ++
      lg00AdvLow_0_7260_rr_w0_3)]

def lg00AdvLow_0_7261_rr : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [55, 1], 177, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 177, 32⟩
  target := ⟨[-8, -11], [17, 23], [55, 1], 177, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7261_rr_w0_0 ++ lg00AdvLow_0_7261_rr_w0_1 ++ lg00AdvLow_0_7261_rr_w0_2 ++
      lg00AdvLow_0_7261_rr_w0_3)]

def lg00AdvLow_0_7263_rr : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [55, 1], 177, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 177, 32⟩
  target := ⟨[-8, -11], [17, 23], [55, 1], 177, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7263_rr_w0_0 ++ lg00AdvLow_0_7263_rr_w0_1 ++ lg00AdvLow_0_7263_rr_w0_2 ++
      lg00AdvLow_0_7263_rr_w0_3)]

def lg00AdvLow_0_7264_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 174, 32⟩
  lb := ⟨[-14, -14], [29, 29], [55, 1], 174, 32⟩
  target := ⟨[-8, -7], [17, 15], [55, 1], 174, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7264_rr_w0_0 ++ lg00AdvLow_0_7264_rr_w0_1 ++ lg00AdvLow_0_7264_rr_w0_2 ++
      lg00AdvLow_0_7264_rr_w0_3)]

def lg00AdvLow_0_7267_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [55, 1], 179, 32⟩
  lb := ⟨[-10, -13], [21, 27], [55, 1], 179, 32⟩
  target := ⟨[-8, -10], [17, 21], [55, 1], 179, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7267_rr_w0_0 ++ lg00AdvLow_0_7267_rr_w0_1 ++ lg00AdvLow_0_7267_rr_w0_2 ++
      lg00AdvLow_0_7267_rr_w0_3)]

def lg00AdvLow_0_7268_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 178, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 178, 32⟩
  target := ⟨[-9, -12], [19, 25], [55, 1], 178, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_7268_rr_w0_0 ++ lg00AdvLow_0_7268_rr_w0_1 ++ lg00AdvLow_0_7268_rr_w0_2 ++
      lg00AdvLow_0_7268_rr_w0_3)]

def lg00AdvLow_0_7270_rr : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [55, 1], 180, 32⟩
  lb := ⟨[-11, -14], [23, 29], [55, 1], 180, 32⟩
  target := ⟨[-9, -12], [19, 25], [55, 1], 180, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_7270_rr_w0_0 ++ lg00AdvLow_0_7270_rr_w0_1 ++ lg00AdvLow_0_7270_rr_w0_2 ++
      lg00AdvLow_0_7270_rr_w0_3)]

def lg00AdvLow_0_7271_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 177, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 177, 32⟩
  target := ⟨[-9, -12], [19, 25], [55, 1], 177, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7271_rr_w0_0 ++ lg00AdvLow_0_7271_rr_w0_1 ++ lg00AdvLow_0_7271_rr_w0_2 ++
      lg00AdvLow_0_7271_rr_w0_3)]

def lg00AdvLow_0_7274_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [52, 1], 178, 32⟩
  lb := ⟨[-10, -12], [21, 26], [52, 1], 178, 32⟩
  target := ⟨[-9, -11], [19, 23], [52, 1], 178, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_7274_ri_w0_0 ++ lg00AdvLow_0_7274_ri_w0_1 ++ lg00AdvLow_0_7274_ri_w0_2 ++
      lg00AdvLow_0_7274_ri_w0_3)]

def lg00AdvLow_0_7275_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 179, 32⟩
  lb := ⟨[-11, -14], [23, 29], [55, 1], 179, 32⟩
  target := ⟨[-9, -11], [19, 23], [55, 1], 179, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7275_ri_w0_0 ++ lg00AdvLow_0_7275_ri_w0_1 ++ lg00AdvLow_0_7275_ri_w0_2 ++
      lg00AdvLow_0_7275_ri_w0_3)]

def lg00AdvLow_0_7277_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [52, 1], 178, 32⟩
  lb := ⟨[-10, -12], [21, 26], [52, 1], 178, 32⟩
  target := ⟨[-9, -11], [19, 23], [52, 1], 178, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7277_ri_w0_0 ++ lg00AdvLow_0_7277_ri_w0_1 ++ lg00AdvLow_0_7277_ri_w0_2 ++
      lg00AdvLow_0_7277_ri_w0_3)]

def lg00AdvLow_0_7278_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 179, 32⟩
  lb := ⟨[-11, -14], [23, 29], [55, 1], 179, 32⟩
  target := ⟨[-9, -12], [19, 25], [55, 1], 179, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7278_ri_w0_0 ++ lg00AdvLow_0_7278_ri_w0_1 ++ lg00AdvLow_0_7278_ri_w0_2 ++
      lg00AdvLow_0_7278_ri_w0_3)]

def lg00AdvLow_0_7280_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [55, 1], 179, 32⟩
  lb := ⟨[-10, -13], [21, 27], [55, 1], 179, 32⟩
  target := ⟨[-8, -10], [17, 21], [55, 1], 179, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7280_rr_w0_0 ++ lg00AdvLow_0_7280_rr_w0_1 ++ lg00AdvLow_0_7280_rr_w0_2 ++
      lg00AdvLow_0_7280_rr_w0_3)]

def lg00AdvLow_0_7281_rr : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [55, 1], 180, 32⟩
  lb := ⟨[-11, -14], [23, 29], [55, 1], 180, 32⟩
  target := ⟨[-9, -12], [19, 25], [55, 1], 180, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_7281_rr_w0_0 ++ lg00AdvLow_0_7281_rr_w0_1 ++ lg00AdvLow_0_7281_rr_w0_2 ++
      lg00AdvLow_0_7281_rr_w0_3)]

def lg00AdvLow_0_7283_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 178, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 178, 32⟩
  target := ⟨[-9, -12], [19, 25], [55, 1], 178, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_7283_rr_w0_0 ++ lg00AdvLow_0_7283_rr_w0_1 ++ lg00AdvLow_0_7283_rr_w0_2 ++
      lg00AdvLow_0_7283_rr_w0_3)]

def lg00AdvLow_0_7284_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 177, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 177, 32⟩
  target := ⟨[-9, -12], [19, 25], [55, 1], 177, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7284_rr_w0_0 ++ lg00AdvLow_0_7284_rr_w0_1 ++ lg00AdvLow_0_7284_rr_w0_2 ++
      lg00AdvLow_0_7284_rr_w0_3)]

def lg00AdvLow_0_7287_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [55, 1], 180, 32⟩
  lb := ⟨[-10, -13], [21, 27], [55, 1], 180, 32⟩
  target := ⟨[-9, -12], [19, 25], [55, 1], 180, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7287_rr_w0_0 ++ lg00AdvLow_0_7287_rr_w0_1 ++ lg00AdvLow_0_7287_rr_w0_2 ++
      lg00AdvLow_0_7287_rr_w0_3)]

def lg00AdvLow_0_7288_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 181, 32⟩
  lb := ⟨[-11, -14], [23, 29], [55, 1], 181, 32⟩
  target := ⟨[-10, -12], [21, 25], [55, 1], 181, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7288_rr_w0_0 ++ lg00AdvLow_0_7288_rr_w0_1 ++ lg00AdvLow_0_7288_rr_w0_2 ++
      lg00AdvLow_0_7288_rr_w0_3)]

def lg00AdvLow_0_7290_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 181, 32⟩
  lb := ⟨[-11, -14], [23, 29], [55, 1], 181, 32⟩
  target := ⟨[-10, -12], [21, 25], [55, 1], 181, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7290_rr_w0_0 ++ lg00AdvLow_0_7290_rr_w0_1 ++ lg00AdvLow_0_7290_rr_w0_2 ++
      lg00AdvLow_0_7290_rr_w0_3)]

def lg00AdvLow_0_7291_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 181, 32⟩
  lb := ⟨[-11, -14], [23, 29], [55, 1], 181, 32⟩
  target := ⟨[-9, -13], [19, 27], [55, 1], 181, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7291_rr_w0_0 ++ lg00AdvLow_0_7291_rr_w0_1 ++ lg00AdvLow_0_7291_rr_w0_2 ++
      lg00AdvLow_0_7291_rr_w0_3)]

def lg00AdvLow_4_0_0_0_0_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 205, 32⟩
  lb := ⟨[-16, -17], [33, 35], [55, 1], 205, 32⟩
  target := ⟨[-18, -18], [37, 37], [55, 1], 205, 32⟩
  scale := 140
  outLog := 134
  rounded :=
    [(lg00AdvLow_4_0_0_0_0_rr_w0_0 ++ lg00AdvLow_4_0_0_0_0_rr_w0_1 ++ lg00AdvLow_4_0_0_0_0_rr_w0_2
      ++ lg00AdvLow_4_0_0_0_0_rr_w0_3), (lg00AdvLow_4_0_0_0_0_rr_w1_0 ++
      lg00AdvLow_4_0_0_0_0_rr_w1_1 ++ lg00AdvLow_4_0_0_0_0_rr_w1_2 ++
      lg00AdvLow_4_0_0_0_0_rr_w1_3)]

def lg00AdvLow_4_0_0_0_1_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 194, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 194, 32⟩
  target := ⟨[-16, -19], [33, 39], [55, 1], 194, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_0_0_0_1_rr_w0_0 ++ lg00AdvLow_4_0_0_0_1_rr_w0_1 ++ lg00AdvLow_4_0_0_0_1_rr_w0_2
      ++ lg00AdvLow_4_0_0_0_1_rr_w0_3)]

def lg00AdvLow_4_0_0_1_0_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 201, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 201, 32⟩
  target := ⟨[-17, -18], [35, 37], [55, 1], 201, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_0_0_1_0_rr_w0_0 ++ lg00AdvLow_4_0_0_1_0_rr_w0_1 ++ lg00AdvLow_4_0_0_1_0_rr_w0_2
      ++ lg00AdvLow_4_0_0_1_0_rr_w0_3)]

def lg00AdvLow_4_0_0_1_1_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [53, 1], 198, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 198, 32⟩
  target := ⟨[-16, -18], [33, 37], [53, 1], 198, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_0_0_1_1_rr_w0_0 ++ lg00AdvLow_4_0_0_1_1_rr_w0_1 ++ lg00AdvLow_4_0_0_1_1_rr_w0_2
      ++ lg00AdvLow_4_0_0_1_1_rr_w0_3)]

def lg00AdvLow_4_0_1_0_0_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 201, 32⟩
  lb := ⟨[-16, -17], [33, 35], [55, 1], 201, 32⟩
  target := ⟨[-18, -19], [37, 39], [55, 1], 201, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_0_1_0_0_rr_w0_0 ++ lg00AdvLow_4_0_1_0_0_rr_w0_1 ++ lg00AdvLow_4_0_1_0_0_rr_w0_2
      ++ lg00AdvLow_4_0_1_0_0_rr_w0_3), (lg00AdvLow_4_0_1_0_0_rr_w1_0 ++
      lg00AdvLow_4_0_1_0_0_rr_w1_1 ++ lg00AdvLow_4_0_1_0_0_rr_w1_2 ++
      lg00AdvLow_4_0_1_0_0_rr_w1_3)]

def lg00AdvLow_4_0_1_0_1_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 201, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 201, 32⟩
  target := ⟨[-17, -19], [35, 39], [55, 1], 201, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_0_1_0_1_rr_w0_0 ++ lg00AdvLow_4_0_1_0_1_rr_w0_1 ++ lg00AdvLow_4_0_1_0_1_rr_w0_2
      ++ lg00AdvLow_4_0_1_0_1_rr_w0_3)]

def lg00AdvLow_4_0_1_1_0_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 196, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 196, 32⟩
  target := ⟨[-17, -19], [35, 39], [55, 1], 196, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_0_1_1_0_rr_w0_0 ++ lg00AdvLow_4_0_1_1_0_rr_w0_1 ++ lg00AdvLow_4_0_1_1_0_rr_w0_2
      ++ lg00AdvLow_4_0_1_1_0_rr_w0_3)]

def lg00AdvLow_4_0_1_1_1_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [53, 1], 205, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 205, 32⟩
  target := ⟨[-17, -19], [35, 39], [53, 1], 205, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_0_1_1_1_rr_w0_0 ++ lg00AdvLow_4_0_1_1_1_rr_w0_1 ++ lg00AdvLow_4_0_1_1_1_rr_w0_2
      ++ lg00AdvLow_4_0_1_1_1_rr_w0_3)]

def lg00AdvLow_4_0_2_0_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 200, 32⟩
  lb := ⟨[-16, -17], [33, 35], [55, 1], 200, 32⟩
  target := ⟨[-18, -18], [37, 37], [55, 1], 200, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_0_2_0_0_ir_w0_0 ++ lg00AdvLow_4_0_2_0_0_ir_w0_1 ++ lg00AdvLow_4_0_2_0_0_ir_w0_2
      ++ lg00AdvLow_4_0_2_0_0_ir_w0_3), (lg00AdvLow_4_0_2_0_0_ir_w1_0 ++
      lg00AdvLow_4_0_2_0_0_ir_w1_1 ++ lg00AdvLow_4_0_2_0_0_ir_w1_2 ++
      lg00AdvLow_4_0_2_0_0_ir_w1_3)]

def lg00AdvLow_4_0_2_0_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 195, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 195, 32⟩
  target := ⟨[-17, -18], [35, 37], [55, 1], 195, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_0_2_0_1_ir_w0_0 ++ lg00AdvLow_4_0_2_0_1_ir_w0_1 ++ lg00AdvLow_4_0_2_0_1_ir_w0_2
      ++ lg00AdvLow_4_0_2_0_1_ir_w0_3)]

def lg00AdvLow_4_0_2_1_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 195, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 195, 32⟩
  target := ⟨[-17, -18], [35, 37], [55, 1], 195, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_0_2_1_0_ir_w0_0 ++ lg00AdvLow_4_0_2_1_0_ir_w0_1 ++ lg00AdvLow_4_0_2_1_0_ir_w0_2
      ++ lg00AdvLow_4_0_2_1_0_ir_w0_3)]

def lg00AdvLow_4_0_2_1_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [53, 1], 200, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 200, 32⟩
  target := ⟨[-17, -18], [35, 37], [53, 1], 200, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_0_2_1_1_ir_w0_0 ++ lg00AdvLow_4_0_2_1_1_ir_w0_1 ++ lg00AdvLow_4_0_2_1_1_ir_w0_2
      ++ lg00AdvLow_4_0_2_1_1_ir_w0_3)]

def lg00AdvLow_4_0_3_0_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 200, 32⟩
  lb := ⟨[-16, -17], [33, 35], [55, 1], 200, 32⟩
  target := ⟨[-18, -18], [36, 37], [55, 1], 200, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_0_3_0_0_ir_w0_0 ++ lg00AdvLow_4_0_3_0_0_ir_w0_1 ++ lg00AdvLow_4_0_3_0_0_ir_w0_2
      ++ lg00AdvLow_4_0_3_0_0_ir_w0_3), (lg00AdvLow_4_0_3_0_0_ir_w1_0 ++
      lg00AdvLow_4_0_3_0_0_ir_w1_1 ++ lg00AdvLow_4_0_3_0_0_ir_w1_2 ++
      lg00AdvLow_4_0_3_0_0_ir_w1_3)]

def lg00AdvLow_4_0_3_0_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 195, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 195, 32⟩
  target := ⟨[-17, -19], [35, 39], [55, 1], 195, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_0_3_0_1_ir_w0_0 ++ lg00AdvLow_4_0_3_0_1_ir_w0_1 ++ lg00AdvLow_4_0_3_0_1_ir_w0_2
      ++ lg00AdvLow_4_0_3_0_1_ir_w0_3)]

def lg00AdvLow_4_0_3_1_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 195, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 195, 32⟩
  target := ⟨[-17, -18], [35, 37], [55, 1], 195, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_0_3_1_0_ir_w0_0 ++ lg00AdvLow_4_0_3_1_0_ir_w0_1 ++ lg00AdvLow_4_0_3_1_0_ir_w0_2
      ++ lg00AdvLow_4_0_3_1_0_ir_w0_3)]

def lg00AdvLow_4_0_3_1_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [53, 1], 200, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 200, 32⟩
  target := ⟨[-16, -19], [33, 39], [53, 1], 200, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_0_3_1_1_ir_w0_0 ++ lg00AdvLow_4_0_3_1_1_ir_w0_1 ++ lg00AdvLow_4_0_3_1_1_ir_w0_2
      ++ lg00AdvLow_4_0_3_1_1_ir_w0_3)]

def lg00AdvLow_4_1_0_0_0_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 205, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 205, 32⟩
  target := ⟨[-14, -18], [29, 37], [41, 1], 205, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_1_0_0_0_ir_w0_0 ++ lg00AdvLow_4_1_0_0_0_ir_w0_1 ++
      lg00AdvLow_4_1_0_0_0_ir_w0_2)]

def lg00AdvLow_4_1_0_0_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 203, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 203, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 203, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_1_0_0_1_ir_w0_0 ++ lg00AdvLow_4_1_0_0_1_ir_w0_1 ++
      lg00AdvLow_4_1_0_0_1_ir_w0_2)]

def lg00AdvLow_4_1_0_0_2_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -17], [31, 35], [41, 1], 201, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_1_0_0_2_ri_w0_0 ++ lg00AdvLow_4_1_0_0_2_ri_w0_1 ++
      lg00AdvLow_4_1_0_0_2_ri_w0_2)]

def lg00AdvLow_4_1_0_0_3_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -19], [31, 39], [41, 1], 201, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_4_1_0_0_3_ri_w0_0 ++ lg00AdvLow_4_1_0_0_3_ri_w0_1 ++
      lg00AdvLow_4_1_0_0_3_ri_w0_2)]

def lg00AdvLow_4_1_0_1_0_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 198, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 198, 32⟩
  target := ⟨[-14, -18], [29, 37], [41, 1], 198, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_4_1_0_1_0_ir_w0_0 ++ lg00AdvLow_4_1_0_1_0_ir_w0_1 ++
      lg00AdvLow_4_1_0_1_0_ir_w0_2)]

def lg00AdvLow_4_1_0_1_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 207, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 207, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 207, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_1_0_1_1_ir_w0_0 ++ lg00AdvLow_4_1_0_1_1_ir_w0_1 ++
      lg00AdvLow_4_1_0_1_1_ir_w0_2)]

def lg00AdvLow_4_1_0_1_2_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -17], [31, 35], [41, 1], 201, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_4_1_0_1_2_ri_w0_0 ++ lg00AdvLow_4_1_0_1_2_ri_w0_1 ++
      lg00AdvLow_4_1_0_1_2_ri_w0_2)]

def lg00AdvLow_4_1_0_1_3_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 201, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_1_0_1_3_ri_w0_0 ++ lg00AdvLow_4_1_0_1_3_ri_w0_1 ++
      lg00AdvLow_4_1_0_1_3_ri_w0_2)]

def lg00AdvLow_4_1_1_0_0_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 206, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 206, 32⟩
  target := ⟨[-14, -18], [29, 37], [41, 1], 206, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_4_1_1_0_0_ir_w0_0 ++ lg00AdvLow_4_1_1_0_0_ir_w0_1 ++
      lg00AdvLow_4_1_1_0_0_ir_w0_2)]

def lg00AdvLow_4_1_1_0_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 203, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 203, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 203, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_1_1_0_1_ir_w0_0 ++ lg00AdvLow_4_1_1_0_1_ir_w0_1 ++
      lg00AdvLow_4_1_1_0_1_ir_w0_2)]

def lg00AdvLow_4_1_1_0_2_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -17], [31, 35], [41, 1], 201, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_4_1_1_0_2_ri_w0_0 ++ lg00AdvLow_4_1_1_0_2_ri_w0_1 ++
      lg00AdvLow_4_1_1_0_2_ri_w0_2)]

def lg00AdvLow_4_1_1_0_3_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 202, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 202, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 202, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_1_1_0_3_ri_w0_0 ++ lg00AdvLow_4_1_1_0_3_ri_w0_1 ++
      lg00AdvLow_4_1_1_0_3_ri_w0_2)]

def lg00AdvLow_4_1_1_1_0_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 199, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 199, 32⟩
  target := ⟨[-14, -18], [29, 37], [41, 1], 199, 32⟩
  scale := 140
  outLog := 141
  rounded :=
    [(lg00AdvLow_4_1_1_1_0_ir_w0_0 ++ lg00AdvLow_4_1_1_1_0_ir_w0_1 ++
      lg00AdvLow_4_1_1_1_0_ir_w0_2)]

def lg00AdvLow_4_1_1_1_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 208, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 208, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 208, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_1_1_1_1_ir_w0_0 ++ lg00AdvLow_4_1_1_1_1_ir_w0_1 ++
      lg00AdvLow_4_1_1_1_1_ir_w0_2)]

def lg00AdvLow_4_1_1_1_2_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -18], [31, 37], [41, 1], 201, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_1_1_1_2_ri_w0_0 ++ lg00AdvLow_4_1_1_1_2_ri_w0_1 ++
      lg00AdvLow_4_1_1_1_2_ri_w0_2)]

def lg00AdvLow_4_1_1_1_3_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 202, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 202, 32⟩
  target := ⟨[-14, -20], [29, 41], [41, 1], 202, 32⟩
  scale := 140
  outLog := 142
  rounded :=
    [(lg00AdvLow_4_1_1_1_3_ri_w0_0 ++ lg00AdvLow_4_1_1_1_3_ri_w0_1 ++
      lg00AdvLow_4_1_1_1_3_ri_w0_2)]

def lg00AdvLow_4_2_0_0_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 205, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 205, 32⟩
  target := ⟨[-14, -18], [29, 37], [41, 1], 205, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_2_0_0_0_ri_w0_0 ++ lg00AdvLow_4_2_0_0_0_ri_w0_1 ++
      lg00AdvLow_4_2_0_0_0_ri_w0_2)]

def lg00AdvLow_4_2_0_0_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 203, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 203, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 203, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_2_0_0_1_ri_w0_0 ++ lg00AdvLow_4_2_0_0_1_ri_w0_1 ++
      lg00AdvLow_4_2_0_0_1_ri_w0_2)]

def lg00AdvLow_4_2_0_0_2_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -17], [31, 35], [41, 1], 201, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_2_0_0_2_ir_w0_0 ++ lg00AdvLow_4_2_0_0_2_ir_w0_1 ++
      lg00AdvLow_4_2_0_0_2_ir_w0_2)]

def lg00AdvLow_4_2_0_0_3_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -19], [31, 39], [41, 1], 201, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_4_2_0_0_3_ir_w0_0 ++ lg00AdvLow_4_2_0_0_3_ir_w0_1 ++
      lg00AdvLow_4_2_0_0_3_ir_w0_2)]

def lg00AdvLow_4_2_0_1_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 206, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 206, 32⟩
  target := ⟨[-14, -18], [29, 37], [41, 1], 206, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_4_2_0_1_0_ri_w0_0 ++ lg00AdvLow_4_2_0_1_0_ri_w0_1 ++
      lg00AdvLow_4_2_0_1_0_ri_w0_2)]

def lg00AdvLow_4_2_0_1_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 203, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 203, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 203, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_2_0_1_1_ri_w0_0 ++ lg00AdvLow_4_2_0_1_1_ri_w0_1 ++
      lg00AdvLow_4_2_0_1_1_ri_w0_2)]

def lg00AdvLow_4_2_0_1_2_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -17], [31, 35], [41, 1], 201, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_4_2_0_1_2_ir_w0_0 ++ lg00AdvLow_4_2_0_1_2_ir_w0_1 ++
      lg00AdvLow_4_2_0_1_2_ir_w0_2)]

def lg00AdvLow_4_2_0_1_3_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 202, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 202, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 202, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_2_0_1_3_ir_w0_0 ++ lg00AdvLow_4_2_0_1_3_ir_w0_1 ++
      lg00AdvLow_4_2_0_1_3_ir_w0_2)]

def lg00AdvLow_4_2_1_0_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 198, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 198, 32⟩
  target := ⟨[-14, -18], [29, 37], [41, 1], 198, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_4_2_1_0_0_ri_w0_0 ++ lg00AdvLow_4_2_1_0_0_ri_w0_1 ++
      lg00AdvLow_4_2_1_0_0_ri_w0_2)]

def lg00AdvLow_4_2_1_0_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 207, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 207, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 207, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_2_1_0_1_ri_w0_0 ++ lg00AdvLow_4_2_1_0_1_ri_w0_1 ++
      lg00AdvLow_4_2_1_0_1_ri_w0_2)]

def lg00AdvLow_4_2_1_0_2_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -17], [31, 35], [41, 1], 201, 32⟩
  scale := 140
  outLog := 140
  rounded :=
    [(lg00AdvLow_4_2_1_0_2_ir_w0_0 ++ lg00AdvLow_4_2_1_0_2_ir_w0_1 ++
      lg00AdvLow_4_2_1_0_2_ir_w0_2)]

def lg00AdvLow_4_2_1_0_3_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 201, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_2_1_0_3_ir_w0_0 ++ lg00AdvLow_4_2_1_0_3_ir_w0_1 ++
      lg00AdvLow_4_2_1_0_3_ir_w0_2)]

def lg00AdvLow_4_2_1_1_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 199, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 199, 32⟩
  target := ⟨[-14, -18], [29, 37], [41, 1], 199, 32⟩
  scale := 140
  outLog := 141
  rounded :=
    [(lg00AdvLow_4_2_1_1_0_ri_w0_0 ++ lg00AdvLow_4_2_1_1_0_ri_w0_1 ++
      lg00AdvLow_4_2_1_1_0_ri_w0_2)]

def lg00AdvLow_4_2_1_1_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 208, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 208, 32⟩
  target := ⟨[-15, -20], [31, 41], [41, 1], 208, 32⟩
  scale := 140
  outLog := 0
  rounded :=
    [(lg00AdvLow_4_2_1_1_1_ri_w0_0 ++ lg00AdvLow_4_2_1_1_1_ri_w0_1 ++
      lg00AdvLow_4_2_1_1_1_ri_w0_2)]

def lg00AdvLow_4_2_1_1_2_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 201, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 201, 32⟩
  target := ⟨[-15, -18], [31, 37], [41, 1], 201, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_2_1_1_2_ir_w0_0 ++ lg00AdvLow_4_2_1_1_2_ir_w0_1 ++
      lg00AdvLow_4_2_1_1_2_ir_w0_2)]

def lg00AdvLow_4_2_1_1_3_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 202, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 202, 32⟩
  target := ⟨[-14, -20], [29, 41], [41, 1], 202, 32⟩
  scale := 140
  outLog := 142
  rounded :=
    [(lg00AdvLow_4_2_1_1_3_ir_w0_0 ++ lg00AdvLow_4_2_1_1_3_ir_w0_1 ++
      lg00AdvLow_4_2_1_1_3_ir_w0_2)]

def lg00AdvLow_4_3_0_0_0_ri : PackedAdvice where
  la := ⟨[-16, -17], [33, 35], [63, 1], 208, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 208, 32⟩
  target := ⟨[-20, -22], [41, 45], [63, 1], 208, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_3_0_0_0_ri_w0_0 ++ lg00AdvLow_4_3_0_0_0_ri_w0_1 ++ lg00AdvLow_4_3_0_0_0_ri_w0_2
      ++ lg00AdvLow_4_3_0_0_0_ri_w0_3 ++ lg00AdvLow_4_3_0_0_0_ri_w0_4),
      (lg00AdvLow_4_3_0_0_0_ri_w1_0 ++ lg00AdvLow_4_3_0_0_0_ri_w1_1 ++ lg00AdvLow_4_3_0_0_0_ri_w1_2
      ++ lg00AdvLow_4_3_0_0_0_ri_w1_3 ++ lg00AdvLow_4_3_0_0_0_ri_w1_4)]

def lg00AdvLow_4_3_0_0_1_ri : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 203, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 203, 32⟩
  target := ⟨[-20, -24], [41, 49], [63, 1], 203, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_3_0_0_1_ri_w0_0 ++ lg00AdvLow_4_3_0_0_1_ri_w0_1 ++ lg00AdvLow_4_3_0_0_1_ri_w0_2
      ++ lg00AdvLow_4_3_0_0_1_ri_w0_3 ++ lg00AdvLow_4_3_0_0_1_ri_w0_4)]

def lg00AdvLow_4_3_0_1_0_ri : PackedAdvice where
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

def lg00AdvLow_4_3_0_1_1_ri : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 205, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 205, 32⟩
  target := ⟨[-20, -25], [41, 51], [63, 1], 205, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_3_0_1_1_ri_w0_0 ++ lg00AdvLow_4_3_0_1_1_ri_w0_1 ++ lg00AdvLow_4_3_0_1_1_ri_w0_2
      ++ lg00AdvLow_4_3_0_1_1_ri_w0_3 ++ lg00AdvLow_4_3_0_1_1_ri_w0_4)]

def lg00AdvLow_4_3_1_0_0_ri : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 202, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 202, 32⟩
  target := ⟨[-20, -23], [41, 47], [63, 1], 202, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_3_1_0_0_ri_w0_0 ++ lg00AdvLow_4_3_1_0_0_ri_w0_1 ++ lg00AdvLow_4_3_1_0_0_ri_w0_2
      ++ lg00AdvLow_4_3_1_0_0_ri_w0_3 ++ lg00AdvLow_4_3_1_0_0_ri_w0_4)]

def lg00AdvLow_4_3_1_0_1_ri : PackedAdvice where
  la := ⟨[-15, -16], [31, 33], [61, 1], 208, 32⟩
  lb := ⟨[-13, -14], [27, 29], [61, 1], 208, 32⟩
  target := ⟨[-20, -23], [41, 47], [61, 1], 208, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_3_1_0_1_ri_w0_0 ++ lg00AdvLow_4_3_1_0_1_ri_w0_1 ++ lg00AdvLow_4_3_1_0_1_ri_w0_2
      ++ lg00AdvLow_4_3_1_0_1_ri_w0_3 ++ lg00AdvLow_4_3_1_0_1_ri_w0_4)]

def lg00AdvLow_4_3_1_1_0_ri : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [63, 1], 203, 32⟩
  lb := ⟨[-13, -14], [27, 29], [63, 1], 203, 32⟩
  target := ⟨[-20, -24], [41, 49], [63, 1], 203, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_3_1_1_0_ri_w0_0 ++ lg00AdvLow_4_3_1_1_0_ri_w0_1 ++ lg00AdvLow_4_3_1_1_0_ri_w0_2
      ++ lg00AdvLow_4_3_1_1_0_ri_w0_3 ++ lg00AdvLow_4_3_1_1_0_ri_w0_4)]

def lg00AdvLow_4_3_1_1_1_ri : PackedAdvice where
  la := ⟨[-15, -16], [31, 33], [61, 1], 209, 32⟩
  lb := ⟨[-13, -14], [27, 29], [61, 1], 209, 32⟩
  target := ⟨[-20, -24], [41, 49], [61, 1], 209, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_3_1_1_1_ri_w0_0 ++ lg00AdvLow_4_3_1_1_1_ri_w0_1 ++ lg00AdvLow_4_3_1_1_1_ri_w0_2
      ++ lg00AdvLow_4_3_1_1_1_ri_w0_3 ++ lg00AdvLow_4_3_1_1_1_ri_w0_4)]

def lg00AdvLow_4_4_0_0_0_ir : PackedAdvice where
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

def lg00AdvLow_4_4_0_0_1_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [63, 1], 203, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 203, 32⟩
  target := ⟨[-20, -23], [41, 47], [63, 1], 203, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_4_0_0_1_ir_w0_0 ++ lg00AdvLow_4_4_0_0_1_ir_w0_1 ++ lg00AdvLow_4_4_0_0_1_ir_w0_2
      ++ lg00AdvLow_4_4_0_0_1_ir_w0_3 ++ lg00AdvLow_4_4_0_0_1_ir_w0_4)]

def lg00AdvLow_4_4_0_1_0_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [63, 1], 202, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 202, 32⟩
  target := ⟨[-20, -23], [41, 47], [63, 1], 202, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_4_0_1_0_ir_w0_0 ++ lg00AdvLow_4_4_0_1_0_ir_w0_1 ++ lg00AdvLow_4_4_0_1_0_ir_w0_2
      ++ lg00AdvLow_4_4_0_1_0_ir_w0_3 ++ lg00AdvLow_4_4_0_1_0_ir_w0_4)]

def lg00AdvLow_4_4_0_1_1_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [61, 1], 208, 32⟩
  lb := ⟨[-15, -16], [31, 33], [61, 1], 208, 32⟩
  target := ⟨[-20, -23], [41, 47], [61, 1], 208, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_4_0_1_1_ir_w0_0 ++ lg00AdvLow_4_4_0_1_1_ir_w0_1 ++ lg00AdvLow_4_4_0_1_1_ir_w0_2
      ++ lg00AdvLow_4_4_0_1_1_ir_w0_3 ++ lg00AdvLow_4_4_0_1_1_ir_w0_4)]

def lg00AdvLow_4_4_1_0_0_ir : PackedAdvice where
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

def lg00AdvLow_4_4_1_0_1_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [63, 1], 205, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 205, 32⟩
  target := ⟨[-19, -23], [39, 47], [63, 1], 205, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_4_1_0_1_ir_w0_0 ++ lg00AdvLow_4_4_1_0_1_ir_w0_1 ++ lg00AdvLow_4_4_1_0_1_ir_w0_2
      ++ lg00AdvLow_4_4_1_0_1_ir_w0_3 ++ lg00AdvLow_4_4_1_0_1_ir_w0_4)]

def lg00AdvLow_4_4_1_1_0_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [63, 1], 203, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 203, 32⟩
  target := ⟨[-20, -23], [41, 47], [63, 1], 203, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_4_1_1_0_ir_w0_0 ++ lg00AdvLow_4_4_1_1_0_ir_w0_1 ++ lg00AdvLow_4_4_1_1_0_ir_w0_2
      ++ lg00AdvLow_4_4_1_1_0_ir_w0_3 ++ lg00AdvLow_4_4_1_1_0_ir_w0_4)]

def lg00AdvLow_4_4_1_1_1_ir : PackedAdvice where
  la := ⟨[-14, -14], [29, 29], [61, 1], 209, 32⟩
  lb := ⟨[-15, -16], [31, 33], [61, 1], 209, 32⟩
  target := ⟨[-19, -23], [39, 47], [61, 1], 209, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_4_1_1_1_ir_w0_0 ++ lg00AdvLow_4_4_1_1_1_ir_w0_1 ++ lg00AdvLow_4_4_1_1_1_ir_w0_2
      ++ lg00AdvLow_4_4_1_1_1_ir_w0_3 ++ lg00AdvLow_4_4_1_1_1_ir_w0_4)]

def lg00AdvLow_4_5_0_0_0_ir : PackedAdvice where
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

def lg00AdvLow_4_5_0_0_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 202, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 202, 32⟩
  target := ⟨[-18, -22], [37, 45], [55, 1], 202, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_0_0_1_ir_w0_0 ++ lg00AdvLow_4_5_0_0_1_ir_w0_1 ++ lg00AdvLow_4_5_0_0_1_ir_w0_2
      ++ lg00AdvLow_4_5_0_0_1_ir_w0_3)]

def lg00AdvLow_4_5_0_1_0_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 201, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 201, 32⟩
  target := ⟨[-19, -21], [39, 43], [55, 1], 201, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_5_0_1_0_ir_w0_0 ++ lg00AdvLow_4_5_0_1_0_ir_w0_1 ++ lg00AdvLow_4_5_0_1_0_ir_w0_2
      ++ lg00AdvLow_4_5_0_1_0_ir_w0_3)]

def lg00AdvLow_4_5_0_1_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [53, 1], 206, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 206, 32⟩
  target := ⟨[-18, -21], [37, 43], [53, 1], 206, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_5_0_1_1_ir_w0_0 ++ lg00AdvLow_4_5_0_1_1_ir_w0_1 ++ lg00AdvLow_4_5_0_1_1_ir_w0_2
      ++ lg00AdvLow_4_5_0_1_1_ir_w0_3)]

def lg00AdvLow_4_5_1_0_0_ir : PackedAdvice where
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

def lg00AdvLow_4_5_1_0_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 204, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 204, 32⟩
  target := ⟨[-20, -23], [41, 47], [55, 1], 204, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_5_1_0_1_ir_w0_0 ++ lg00AdvLow_4_5_1_0_1_ir_w0_1 ++ lg00AdvLow_4_5_1_0_1_ir_w0_2
      ++ lg00AdvLow_4_5_1_0_1_ir_w0_3)]

def lg00AdvLow_4_5_1_1_0_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 203, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 203, 32⟩
  target := ⟨[-20, -23], [41, 47], [55, 1], 203, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_1_1_0_ir_w0_0 ++ lg00AdvLow_4_5_1_1_0_ir_w0_1 ++ lg00AdvLow_4_5_1_1_0_ir_w0_2
      ++ lg00AdvLow_4_5_1_1_0_ir_w0_3)]

def lg00AdvLow_4_5_1_1_1_ir : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [53, 1], 208, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 208, 32⟩
  target := ⟨[-19, -22], [39, 45], [53, 1], 208, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_5_1_1_1_ir_w0_0 ++ lg00AdvLow_4_5_1_1_1_ir_w0_1 ++ lg00AdvLow_4_5_1_1_1_ir_w0_2
      ++ lg00AdvLow_4_5_1_1_1_ir_w0_3)]

def lg00AdvLow_4_5_2_0_0_rr : PackedAdvice where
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

def lg00AdvLow_4_5_2_0_1_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 202, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 202, 32⟩
  target := ⟨[-19, -21], [39, 43], [55, 1], 202, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_5_2_0_1_rr_w0_0 ++ lg00AdvLow_4_5_2_0_1_rr_w0_1 ++ lg00AdvLow_4_5_2_0_1_rr_w0_2
      ++ lg00AdvLow_4_5_2_0_1_rr_w0_3)]

def lg00AdvLow_4_5_2_1_0_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 202, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 202, 32⟩
  target := ⟨[-19, -21], [39, 43], [55, 1], 202, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_2_1_0_rr_w0_0 ++ lg00AdvLow_4_5_2_1_0_rr_w0_1 ++ lg00AdvLow_4_5_2_1_0_rr_w0_2
      ++ lg00AdvLow_4_5_2_1_0_rr_w0_3)]

def lg00AdvLow_4_5_2_1_1_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [53, 1], 207, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 207, 32⟩
  target := ⟨[-19, -21], [39, 43], [53, 1], 207, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_2_1_1_rr_w0_0 ++ lg00AdvLow_4_5_2_1_1_rr_w0_1 ++ lg00AdvLow_4_5_2_1_1_rr_w0_2
      ++ lg00AdvLow_4_5_2_1_1_rr_w0_3)]

def lg00AdvLow_4_5_3_0_0_rr : PackedAdvice where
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

def lg00AdvLow_4_5_3_0_1_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 204, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 204, 32⟩
  target := ⟨[-19, -23], [39, 47], [55, 1], 204, 32⟩
  scale := 139
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_3_0_1_rr_w0_0 ++ lg00AdvLow_4_5_3_0_1_rr_w0_1 ++ lg00AdvLow_4_5_3_0_1_rr_w0_2
      ++ lg00AdvLow_4_5_3_0_1_rr_w0_3)]

def lg00AdvLow_4_5_3_1_0_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [55, 1], 202, 32⟩
  lb := ⟨[-15, -17], [31, 35], [55, 1], 202, 32⟩
  target := ⟨[-19, -22], [39, 45], [55, 1], 202, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_5_3_1_0_rr_w0_0 ++ lg00AdvLow_4_5_3_1_0_rr_w0_1 ++ lg00AdvLow_4_5_3_1_0_rr_w0_2
      ++ lg00AdvLow_4_5_3_1_0_rr_w0_3)]

def lg00AdvLow_4_5_3_1_1_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [53, 1], 208, 32⟩
  lb := ⟨[-15, -16], [31, 33], [53, 1], 208, 32⟩
  target := ⟨[-19, -22], [39, 45], [53, 1], 208, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_5_3_1_1_rr_w0_0 ++ lg00AdvLow_4_5_3_1_1_rr_w0_1 ++ lg00AdvLow_4_5_3_1_1_rr_w0_2
      ++ lg00AdvLow_4_5_3_1_1_rr_w0_3)]

def lg00AdvLow_4_6_0_0_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 207, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 207, 32⟩
  target := ⟨[-18, -20], [37, 41], [49, 1], 207, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_6_0_0_0_ri_w0_0 ++ lg00AdvLow_4_6_0_0_0_ri_w0_1 ++ lg00AdvLow_4_6_0_0_0_ri_w0_2
      ++ lg00AdvLow_4_6_0_0_0_ri_w0_3)]

def lg00AdvLow_4_6_0_0_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 200, 32⟩
  target := ⟨[-16, -21], [33, 43], [49, 1], 200, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_0_0_1_ri_w0_0 ++ lg00AdvLow_4_6_0_0_1_ri_w0_1 ++ lg00AdvLow_4_6_0_0_1_ri_w0_2
      ++ lg00AdvLow_4_6_0_0_1_ri_w0_3)]

def lg00AdvLow_4_6_0_1_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 207, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 207, 32⟩
  target := ⟨[-17, -20], [35, 41], [49, 1], 207, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_0_1_0_ri_w0_0 ++ lg00AdvLow_4_6_0_1_0_ri_w0_1 ++ lg00AdvLow_4_6_0_1_0_ri_w0_2
      ++ lg00AdvLow_4_6_0_1_0_ri_w0_3)]

def lg00AdvLow_4_6_0_1_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-16, -21], [33, 43], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_0_1_1_ri_w0_0 ++ lg00AdvLow_4_6_0_1_1_ri_w0_1 ++ lg00AdvLow_4_6_0_1_1_ri_w0_2
      ++ lg00AdvLow_4_6_0_1_1_ri_w0_3)]

def lg00AdvLow_4_6_1_0_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-19, -21], [39, 43], [49, 1], 202, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_6_1_0_0_ri_w0_0 ++ lg00AdvLow_4_6_1_0_0_ri_w0_1 ++ lg00AdvLow_4_6_1_0_0_ri_w0_2
      ++ lg00AdvLow_4_6_1_0_0_ri_w0_3)]

def lg00AdvLow_4_6_1_0_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 207, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 207, 32⟩
  target := ⟨[-18, -22], [37, 45], [49, 1], 207, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_1_0_1_ri_w0_0 ++ lg00AdvLow_4_6_1_0_1_ri_w0_1 ++ lg00AdvLow_4_6_1_0_1_ri_w0_2
      ++ lg00AdvLow_4_6_1_0_1_ri_w0_3)]

def lg00AdvLow_4_6_1_1_0_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 203, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 203, 32⟩
  target := ⟨[-18, -22], [37, 45], [49, 1], 203, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_1_1_0_ri_w0_0 ++ lg00AdvLow_4_6_1_1_0_ri_w0_1 ++ lg00AdvLow_4_6_1_1_0_ri_w0_2
      ++ lg00AdvLow_4_6_1_1_0_ri_w0_3)]

def lg00AdvLow_4_6_1_1_1_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 209, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 209, 32⟩
  target := ⟨[-18, -23], [37, 47], [49, 1], 209, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_6_1_1_1_ri_w0_0 ++ lg00AdvLow_4_6_1_1_1_ri_w0_1 ++ lg00AdvLow_4_6_1_1_1_ri_w0_2
      ++ lg00AdvLow_4_6_1_1_1_ri_w0_3)]

def lg00AdvLow_4_6_2_0_0_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 201, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 201, 32⟩
  target := ⟨[-18, -19], [37, 39], [49, 1], 201, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_2_0_0_ii_w0_0 ++ lg00AdvLow_4_6_2_0_0_ii_w0_1 ++ lg00AdvLow_4_6_2_0_0_ii_w0_2
      ++ lg00AdvLow_4_6_2_0_0_ii_w0_3)]

def lg00AdvLow_4_6_2_0_1_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-17, -20], [35, 41], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_2_0_1_ii_w0_0 ++ lg00AdvLow_4_6_2_0_1_ii_w0_1 ++ lg00AdvLow_4_6_2_0_1_ii_w0_2
      ++ lg00AdvLow_4_6_2_0_1_ii_w0_3)]

def lg00AdvLow_4_6_2_1_0_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-17, -20], [35, 41], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_2_1_0_ii_w0_0 ++ lg00AdvLow_4_6_2_1_0_ii_w0_1 ++ lg00AdvLow_4_6_2_1_0_ii_w0_2
      ++ lg00AdvLow_4_6_2_1_0_ii_w0_3)]

def lg00AdvLow_4_6_2_1_1_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 203, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 203, 32⟩
  target := ⟨[-17, -21], [35, 43], [49, 1], 203, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_6_2_1_1_ii_w0_0 ++ lg00AdvLow_4_6_2_1_1_ii_w0_1 ++ lg00AdvLow_4_6_2_1_1_ii_w0_2
      ++ lg00AdvLow_4_6_2_1_1_ii_w0_3)]

def lg00AdvLow_4_6_3_0_0_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 201, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 201, 32⟩
  target := ⟨[-18, -20], [37, 41], [49, 1], 201, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_3_0_0_ii_w0_0 ++ lg00AdvLow_4_6_3_0_0_ii_w0_1 ++ lg00AdvLow_4_6_3_0_0_ii_w0_2
      ++ lg00AdvLow_4_6_3_0_0_ii_w0_3)]

def lg00AdvLow_4_6_3_0_1_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-17, -21], [35, 43], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_3_0_1_ii_w0_0 ++ lg00AdvLow_4_6_3_0_1_ii_w0_1 ++ lg00AdvLow_4_6_3_0_1_ii_w0_2
      ++ lg00AdvLow_4_6_3_0_1_ii_w0_3)]

def lg00AdvLow_4_6_3_1_0_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 202, 32⟩
  target := ⟨[-17, -21], [35, 43], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_6_3_1_0_ii_w0_0 ++ lg00AdvLow_4_6_3_1_0_ii_w0_1 ++ lg00AdvLow_4_6_3_1_0_ii_w0_2
      ++ lg00AdvLow_4_6_3_1_0_ii_w0_3)]

def lg00AdvLow_4_6_3_1_1_ii : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 203, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 203, 32⟩
  target := ⟨[-17, -22], [35, 45], [49, 1], 203, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_6_3_1_1_ii_w0_0 ++ lg00AdvLow_4_6_3_1_1_ii_w0_1 ++ lg00AdvLow_4_6_3_1_1_ii_w0_2
      ++ lg00AdvLow_4_6_3_1_1_ii_w0_3)]

def lg00AdvLow_4_7_0_0_0_ii : PackedAdvice where
  la := ⟨[-10, -12], [23, 24], [52, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [52, 1], 197, 32⟩
  target := ⟨[-17, -18], [35, 37], [52, 1], 197, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_7_0_0_0_ii_w0_0 ++ lg00AdvLow_4_7_0_0_0_ii_w0_1 ++ lg00AdvLow_4_7_0_0_0_ii_w0_2
      ++ lg00AdvLow_4_7_0_0_0_ii_w0_3)]

def lg00AdvLow_4_7_0_0_1_ii : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 198, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 198, 32⟩
  target := ⟨[-15, -19], [31, 39], [47, 1], 198, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_4_7_0_0_1_ii_w0_0 ++ lg00AdvLow_4_7_0_0_1_ii_w0_1 ++ lg00AdvLow_4_7_0_0_1_ii_w0_2
      ++ lg00AdvLow_4_7_0_0_1_ii_w0_3)]

def lg00AdvLow_4_7_0_0_2_rr : PackedAdvice where
  la := ⟨[-14, -12], [29, 25], [53, 1], 207, 32⟩
  lb := ⟨[-14, -14], [29, 29], [53, 1], 207, 32⟩
  target := ⟨[-18, -19], [37, 39], [53, 1], 207, 32⟩
  scale := 140
  outLog := 134
  rounded :=
    [(lg00AdvLow_4_7_0_0_2_rr_w0_0 ++ lg00AdvLow_4_7_0_0_2_rr_w0_1 ++ lg00AdvLow_4_7_0_0_2_rr_w0_2
      ++ lg00AdvLow_4_7_0_0_2_rr_w0_3)]

def lg00AdvLow_4_7_0_0_3_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [57, 1], 201, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 201, 32⟩
  target := ⟨[-17, -22], [35, 45], [57, 1], 201, 32⟩
  scale := 139
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_0_0_3_rr_w0_0 ++ lg00AdvLow_4_7_0_0_3_rr_w0_1 ++ lg00AdvLow_4_7_0_0_3_rr_w0_2
      ++ lg00AdvLow_4_7_0_0_3_rr_w0_3 ++ lg00AdvLow_4_7_0_0_3_rr_w0_4)]

def lg00AdvLow_4_7_0_1_0_ii : PackedAdvice where
  la := ⟨[-10, -12], [23, 24], [52, 1], 197, 32⟩
  lb := ⟨[-14, -14], [29, 29], [52, 1], 197, 32⟩
  target := ⟨[-17, -17], [35, 35], [52, 1], 197, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_0_1_0_ii_w0_0 ++ lg00AdvLow_4_7_0_1_0_ii_w0_1 ++ lg00AdvLow_4_7_0_1_0_ii_w0_2
      ++ lg00AdvLow_4_7_0_1_0_ii_w0_3)]

def lg00AdvLow_4_7_0_1_1_ii : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 198, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 198, 32⟩
  target := ⟨[-15, -19], [31, 39], [47, 1], 198, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_0_1_1_ii_w0_0 ++ lg00AdvLow_4_7_0_1_1_ii_w0_1 ++ lg00AdvLow_4_7_0_1_1_ii_w0_2
      ++ lg00AdvLow_4_7_0_1_1_ii_w0_3)]

def lg00AdvLow_4_7_0_1_2_rr : PackedAdvice where
  la := ⟨[-14, -12], [29, 25], [53, 1], 202, 32⟩
  lb := ⟨[-13, -14], [27, 29], [53, 1], 202, 32⟩
  target := ⟨[-17, -18], [35, 37], [53, 1], 202, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_0_1_2_rr_w0_0 ++ lg00AdvLow_4_7_0_1_2_rr_w0_1 ++ lg00AdvLow_4_7_0_1_2_rr_w0_2
      ++ lg00AdvLow_4_7_0_1_2_rr_w0_3)]

def lg00AdvLow_4_7_0_1_3_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [57, 1], 208, 32⟩
  lb := ⟨[-13, -14], [27, 29], [57, 1], 208, 32⟩
  target := ⟨[-17, -21], [35, 43], [57, 1], 208, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_0_1_3_rr_w0_0 ++ lg00AdvLow_4_7_0_1_3_rr_w0_1 ++ lg00AdvLow_4_7_0_1_3_rr_w0_2
      ++ lg00AdvLow_4_7_0_1_3_rr_w0_3 ++ lg00AdvLow_4_7_0_1_3_rr_w0_4)]

def lg00AdvLow_4_7_1_0_0_ii : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 200, 32⟩
  target := ⟨[-17, -19], [35, 39], [49, 1], 200, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_1_0_0_ii_w0_0 ++ lg00AdvLow_4_7_1_0_0_ii_w0_1 ++ lg00AdvLow_4_7_1_0_0_ii_w0_2
      ++ lg00AdvLow_4_7_1_0_0_ii_w0_3)]

def lg00AdvLow_4_7_1_0_1_ii : PackedAdvice where
  la := ⟨[-8, -13], [18, 28], [56, 1], 200, 32⟩
  lb := ⟨[-13, -14], [27, 29], [56, 1], 200, 32⟩
  target := ⟨[-17, -21], [35, 43], [56, 1], 200, 32⟩
  scale := 139
  outLog := 138
  rounded :=
    [(lg00AdvLow_4_7_1_0_1_ii_w0_0 ++ lg00AdvLow_4_7_1_0_1_ii_w0_1 ++ lg00AdvLow_4_7_1_0_1_ii_w0_2
      ++ lg00AdvLow_4_7_1_0_1_ii_w0_3)]

def lg00AdvLow_4_7_1_0_2_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [57, 1], 208, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 208, 32⟩
  target := ⟨[-18, -21], [37, 43], [57, 1], 208, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_7_1_0_2_rr_w0_0 ++ lg00AdvLow_4_7_1_0_2_rr_w0_1 ++ lg00AdvLow_4_7_1_0_2_rr_w0_2
      ++ lg00AdvLow_4_7_1_0_2_rr_w0_3 ++ lg00AdvLow_4_7_1_0_2_rr_w0_4)]

def lg00AdvLow_4_7_1_0_3_rr : PackedAdvice where
  la := ⟨[-10, -14], [21, 29], [57, 1], 204, 32⟩
  lb := ⟨[-14, -14], [29, 29], [57, 1], 204, 32⟩
  target := ⟨[-18, -23], [37, 47], [57, 1], 204, 32⟩
  scale := 140
  outLog := 135
  rounded :=
    [(lg00AdvLow_4_7_1_0_3_rr_w0_0 ++ lg00AdvLow_4_7_1_0_3_rr_w0_1 ++ lg00AdvLow_4_7_1_0_3_rr_w0_2
      ++ lg00AdvLow_4_7_1_0_3_rr_w0_3 ++ lg00AdvLow_4_7_1_0_3_rr_w0_4)]

def lg00AdvLow_4_7_1_1_0_ii : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 200, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 200, 32⟩
  target := ⟨[-17, -19], [35, 39], [49, 1], 200, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_4_7_1_1_0_ii_w0_0 ++ lg00AdvLow_4_7_1_1_0_ii_w0_1 ++ lg00AdvLow_4_7_1_1_0_ii_w0_2
      ++ lg00AdvLow_4_7_1_1_0_ii_w0_3)]

def lg00AdvLow_4_7_1_1_1_ii : PackedAdvice where
  la := ⟨[-8, -13], [18, 28], [56, 1], 200, 32⟩
  lb := ⟨[-13, -14], [27, 29], [56, 1], 200, 32⟩
  target := ⟨[-17, -21], [35, 43], [56, 1], 200, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_1_1_1_ii_w0_0 ++ lg00AdvLow_4_7_1_1_1_ii_w0_1 ++ lg00AdvLow_4_7_1_1_1_ii_w0_2
      ++ lg00AdvLow_4_7_1_1_1_ii_w0_3)]

def lg00AdvLow_4_7_1_1_2_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [57, 1], 204, 32⟩
  lb := ⟨[-13, -14], [27, 29], [57, 1], 204, 32⟩
  target := ⟨[-17, -20], [35, 41], [57, 1], 204, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_4_7_1_1_2_rr_w0_0 ++ lg00AdvLow_4_7_1_1_2_rr_w0_1 ++ lg00AdvLow_4_7_1_1_2_rr_w0_2
      ++ lg00AdvLow_4_7_1_1_2_rr_w0_3 ++ lg00AdvLow_4_7_1_1_2_rr_w0_4)]


end KAM.LG00Cert
