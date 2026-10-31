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
public import KAM.LG00Cert.Data.B1

/-!
# LG00 advice records and books, part 2 (generated)
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

def lg00AdvLow_0_2439_ri : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [43, 1], 175, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 175, 32⟩
  target := ⟨[-7, -10], [15, 21], [43, 1], 175, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2439_ri_w0_0 ++ lg00AdvLow_0_2439_ri_w0_1 ++ lg00AdvLow_0_2439_ri_w0_2 ++
      lg00AdvLow_0_2439_ri_w0_3)]

def lg00AdvLow_0_2440_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 175, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 175, 32⟩
  target := ⟨[-8, -11], [17, 23], [45, 1], 175, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_2440_ri_w0_0 ++ lg00AdvLow_0_2440_ri_w0_1 ++ lg00AdvLow_0_2440_ri_w0_2 ++
      lg00AdvLow_0_2440_ri_w0_3)]

def lg00AdvLow_0_2441_ri : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [43, 1], 174, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 174, 32⟩
  target := ⟨[-8, -7], [17, 15], [43, 1], 174, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2441_ri_w0_0 ++ lg00AdvLow_0_2441_ri_w0_1 ++ lg00AdvLow_0_2441_ri_w0_2 ++
      lg00AdvLow_0_2441_ri_w0_3)]

def lg00AdvLow_0_2442_ri : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [43, 1], 175, 32⟩
  lb := ⟨[-14, -14], [29, 29], [43, 1], 175, 32⟩
  target := ⟨[-7, -10], [15, 21], [43, 1], 175, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2442_ri_w0_0 ++ lg00AdvLow_0_2442_ri_w0_1 ++ lg00AdvLow_0_2442_ri_w0_2 ++
      lg00AdvLow_0_2442_ri_w0_3)]

def lg00AdvLow_0_2443_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 178, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 178, 32⟩
  target := ⟨[-8, -11], [17, 23], [49, 1], 178, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_2443_rr_w0_0 ++ lg00AdvLow_0_2443_rr_w0_1 ++ lg00AdvLow_0_2443_rr_w0_2 ++
      lg00AdvLow_0_2443_rr_w0_3)]

def lg00AdvLow_0_2444_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 179, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 179, 32⟩
  target := ⟨[-8, -11], [17, 23], [49, 1], 179, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_2444_rr_w0_0 ++ lg00AdvLow_0_2444_rr_w0_1 ++ lg00AdvLow_0_2444_rr_w0_2 ++
      lg00AdvLow_0_2444_rr_w0_3)]

def lg00AdvLow_0_2445_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 174, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 174, 32⟩
  target := ⟨[-8, -8], [17, 17], [45, 1], 174, 32⟩
  scale := 142
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2445_ri_w0_0 ++ lg00AdvLow_0_2445_ri_w0_1 ++ lg00AdvLow_0_2445_ri_w0_2 ++
      lg00AdvLow_0_2445_ri_w0_3)]

def lg00AdvLow_0_2446_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 175, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 175, 32⟩
  target := ⟨[-8, -11], [17, 23], [45, 1], 175, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_2446_ri_w0_0 ++ lg00AdvLow_0_2446_ri_w0_1 ++ lg00AdvLow_0_2446_ri_w0_2 ++
      lg00AdvLow_0_2446_ri_w0_3)]

def lg00AdvLow_0_2447_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 179, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 179, 32⟩
  target := ⟨[-8, -11], [17, 23], [49, 1], 179, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_2447_rr_w0_0 ++ lg00AdvLow_0_2447_rr_w0_1 ++ lg00AdvLow_0_2447_rr_w0_2 ++
      lg00AdvLow_0_2447_rr_w0_3)]

def lg00AdvLow_0_2578_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 186, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 186, 32⟩
  target := ⟨[-8, -8], [17, 17], [41, 1], 186, 32⟩
  scale := 142
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_2578_rr_w0_0 ++ lg00AdvLow_0_2578_rr_w0_1 ++ lg00AdvLow_0_2578_rr_w0_2)]

def lg00AdvLow_0_2585_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [37, 1], 176, 32⟩
  lb := ⟨[-7, -10], [15, 21], [37, 1], 176, 32⟩
  target := ⟨[-6, -6], [13, 13], [37, 1], 176, 32⟩
  scale := 144
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_2585_rr_w0_0 ++ lg00AdvLow_0_2585_rr_w0_1 ++ lg00AdvLow_0_2585_rr_w0_2)]

def lg00AdvLow_0_2586_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 179, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 179, 32⟩
  target := ⟨[-6, -6], [13, 13], [41, 1], 179, 32⟩
  scale := 143
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_2586_rr_w0_0 ++ lg00AdvLow_0_2586_rr_w0_1 ++ lg00AdvLow_0_2586_rr_w0_2)]

def lg00AdvLow_1_23_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [45, 1], 200, 32⟩
  lb := ⟨[-10, -11], [22, 25], [45, 1], 200, 32⟩
  target := ⟨[-14, -16], [30, 35], [45, 1], 200, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_23_0_ir_w0_0 ++ lg00AdvLow_1_23_0_ir_w0_1 ++ lg00AdvLow_1_23_0_ir_w0_2 ++
      lg00AdvLow_1_23_0_ir_w0_3)]

def lg00AdvLow_1_23_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [45, 1], 200, 32⟩
  lb := ⟨[-10, -11], [22, 25], [45, 1], 200, 32⟩
  target := ⟨[-14, -16], [30, 35], [45, 1], 200, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_23_1_ir_w0_0 ++ lg00AdvLow_1_23_1_ir_w0_1 ++ lg00AdvLow_1_23_1_ir_w0_2 ++
      lg00AdvLow_1_23_1_ir_w0_3)]

def lg00AdvLow_0_2709_ri : PackedAdvice where
  la := ⟨[-5, -5], [11, 11], [37, 1], 167, 32⟩
  lb := ⟨[-14, -13], [29, 27], [37, 1], 167, 32⟩
  target := ⟨[-6, -5], [13, 11], [37, 1], 167, 32⟩
  scale := 144
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_2709_ri_w0_0 ++ lg00AdvLow_0_2709_ri_w0_1 ++ lg00AdvLow_0_2709_ri_w0_2)]

def lg00AdvLow_0_2710_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [43, 1], 173, 32⟩
  lb := ⟨[-14, -13], [29, 27], [43, 1], 173, 32⟩
  target := ⟨[-6, -5], [13, 11], [43, 1], 173, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2710_rr_w0_0 ++ lg00AdvLow_0_2710_rr_w0_1 ++ lg00AdvLow_0_2710_rr_w0_2 ++
      lg00AdvLow_0_2710_rr_w0_3)]

def lg00AdvLow_0_2711_rr : PackedAdvice where
  la := ⟨[-5, -5], [11, 11], [37, 1], 168, 32⟩
  lb := ⟨[-14, -13], [29, 27], [37, 1], 168, 32⟩
  target := ⟨[-6, -5], [13, 11], [37, 1], 168, 32⟩
  scale := 144
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_2711_rr_w0_0 ++ lg00AdvLow_0_2711_rr_w0_1 ++ lg00AdvLow_0_2711_rr_w0_2)]

def lg00AdvLow_0_2712_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [43, 1], 171, 32⟩
  lb := ⟨[-14, -13], [29, 27], [43, 1], 171, 32⟩
  target := ⟨[-6, -6], [13, 13], [43, 1], 171, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2712_ri_w0_0 ++ lg00AdvLow_0_2712_ri_w0_1 ++ lg00AdvLow_0_2712_ri_w0_2 ++
      lg00AdvLow_0_2712_ri_w0_3)]

def lg00AdvLow_0_2713_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [43, 1], 171, 32⟩
  lb := ⟨[-14, -13], [29, 27], [43, 1], 171, 32⟩
  target := ⟨[-6, -6], [13, 13], [43, 1], 171, 32⟩
  scale := 143
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2713_ri_w0_0 ++ lg00AdvLow_0_2713_ri_w0_1 ++ lg00AdvLow_0_2713_ri_w0_2 ++
      lg00AdvLow_0_2713_ri_w0_3)]

def lg00AdvLow_0_2714_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [47, 1], 176, 32⟩
  lb := ⟨[-14, -13], [29, 27], [47, 1], 176, 32⟩
  target := ⟨[-8, -7], [17, 15], [47, 1], 176, 32⟩
  scale := 143
  outLog := 134
  rounded :=
    [(lg00AdvLow_0_2714_rr_w0_0 ++ lg00AdvLow_0_2714_rr_w0_1 ++ lg00AdvLow_0_2714_rr_w0_2 ++
      lg00AdvLow_0_2714_rr_w0_3)]

def lg00AdvLow_3_2745_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [41, 1], 205, 32⟩
  lb := ⟨[-9, -10], [19, 21], [41, 1], 205, 32⟩
  target := ⟨[-12, -13], [25, 27], [41, 1], 205, 32⟩
  scale := 141
  outLog := 136
  rounded :=
    [(lg00AdvLow_3_2745_rr_w0_0 ++ lg00AdvLow_3_2745_rr_w0_1 ++ lg00AdvLow_3_2745_rr_w0_2)]

def lg00AdvLow_2_0_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [41, 1], 205, 32⟩
  lb := ⟨[-9, -10], [19, 21], [41, 1], 205, 32⟩
  target := ⟨[-12, -12], [25, 25], [41, 1], 205, 32⟩
  scale := 141
  outLog := 139
  rounded :=
    [(lg00AdvLow_2_0_rr_w0_0 ++ lg00AdvLow_2_0_rr_w0_1 ++ lg00AdvLow_2_0_rr_w0_2)]

def lg00AdvLow_0_2747_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [41, 1], 205, 32⟩
  lb := ⟨[-9, -10], [19, 21], [41, 1], 205, 32⟩
  target := ⟨[-12, -12], [25, 25], [41, 1], 205, 32⟩
  scale := 141
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_2747_rr_w0_0 ++ lg00AdvLow_0_2747_rr_w0_1 ++ lg00AdvLow_0_2747_rr_w0_2)]

def lg00AdvLow_0_2748_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [43, 1], 205, 32⟩
  lb := ⟨[-12, -11], [25, 23], [43, 1], 205, 32⟩
  target := ⟨[-13, -12], [27, 25], [43, 1], 205, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2748_rr_w0_0 ++ lg00AdvLow_0_2748_rr_w0_1 ++ lg00AdvLow_0_2748_rr_w0_2 ++
      lg00AdvLow_0_2748_rr_w0_3)]

def lg00AdvLow_3_2772_rr : PackedAdvice where
  la := ⟨[-10, -13], [21, 27], [53, 1], 205, 32⟩
  lb := ⟨[-10, -13], [21, 27], [53, 1], 205, 32⟩
  target := ⟨[-14, -17], [29, 35], [53, 1], 205, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_3_2772_rr_w0_0 ++ lg00AdvLow_3_2772_rr_w0_1 ++ lg00AdvLow_3_2772_rr_w0_2 ++
      lg00AdvLow_3_2772_rr_w0_3)]

def lg00AdvLow_2_1_rr : PackedAdvice where
  la := ⟨[-11, -14], [23, 29], [55, 1], 205, 32⟩
  lb := ⟨[-10, -13], [21, 27], [55, 1], 205, 32⟩
  target := ⟨[-14, -18], [29, 37], [55, 1], 205, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_2_1_rr_w0_0 ++ lg00AdvLow_2_1_rr_w0_1 ++ lg00AdvLow_2_1_rr_w0_2 ++
      lg00AdvLow_2_1_rr_w0_3)]

def lg00AdvLow_0_2774_rr : PackedAdvice where
  la := ⟨[-11, -14], [23, 29], [57, 1], 205, 32⟩
  lb := ⟨[-11, -14], [23, 29], [57, 1], 205, 32⟩
  target := ⟨[-15, -19], [31, 39], [57, 1], 205, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_2774_rr_w0_0 ++ lg00AdvLow_0_2774_rr_w0_1 ++ lg00AdvLow_0_2774_rr_w0_2 ++
      lg00AdvLow_0_2774_rr_w0_3 ++ lg00AdvLow_0_2774_rr_w0_4)]

def lg00AdvLow_0_2775_rr : PackedAdvice where
  la := ⟨[-11, -14], [23, 29], [57, 1], 205, 32⟩
  lb := ⟨[-11, -14], [23, 29], [57, 1], 205, 32⟩
  target := ⟨[-15, -19], [31, 39], [57, 1], 205, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_2775_rr_w0_0 ++ lg00AdvLow_0_2775_rr_w0_1 ++ lg00AdvLow_0_2775_rr_w0_2 ++
      lg00AdvLow_0_2775_rr_w0_3 ++ lg00AdvLow_0_2775_rr_w0_4)]

def lg00AdvLow_0_2792_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [47, 1], 205, 32⟩
  lb := ⟨[-10, -13], [21, 27], [47, 1], 205, 32⟩
  target := ⟨[-13, -15], [27, 31], [47, 1], 205, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2792_rr_w0_0 ++ lg00AdvLow_0_2792_rr_w0_1 ++ lg00AdvLow_0_2792_rr_w0_2 ++
      lg00AdvLow_0_2792_rr_w0_3)]

def lg00AdvLow_0_2793_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [47, 1], 206, 32⟩
  lb := ⟨[-10, -13], [21, 27], [47, 1], 206, 32⟩
  target := ⟨[-13, -15], [27, 31], [47, 1], 206, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2793_rr_w0_0 ++ lg00AdvLow_0_2793_rr_w0_1 ++ lg00AdvLow_0_2793_rr_w0_2 ++
      lg00AdvLow_0_2793_rr_w0_3)]

def lg00AdvLow_0_2794_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [45, 1], 207, 32⟩
  lb := ⟨[-8, -12], [17, 25], [45, 1], 207, 32⟩
  target := ⟨[-13, -16], [27, 33], [45, 1], 207, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_2794_rr_w0_0 ++ lg00AdvLow_0_2794_rr_w0_1 ++ lg00AdvLow_0_2794_rr_w0_2 ++
      lg00AdvLow_0_2794_rr_w0_3)]

def lg00AdvLow_0_2795_rr : PackedAdvice where
  la := ⟨[-12, -12], [25, 25], [51, 1], 208, 32⟩
  lb := ⟨[-10, -13], [21, 27], [51, 1], 208, 32⟩
  target := ⟨[-14, -16], [29, 33], [51, 1], 208, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_2795_rr_w0_0 ++ lg00AdvLow_0_2795_rr_w0_1 ++ lg00AdvLow_0_2795_rr_w0_2 ++
      lg00AdvLow_0_2795_rr_w0_3)]

def lg00AdvLow_0_2796_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [45, 1], 208, 32⟩
  lb := ⟨[-8, -12], [17, 25], [45, 1], 208, 32⟩
  target := ⟨[-13, -16], [27, 33], [45, 1], 208, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_2796_rr_w0_0 ++ lg00AdvLow_0_2796_rr_w0_1 ++ lg00AdvLow_0_2796_rr_w0_2 ++
      lg00AdvLow_0_2796_rr_w0_3)]

def lg00AdvLow_0_2797_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [45, 1], 208, 32⟩
  lb := ⟨[-8, -12], [17, 25], [45, 1], 208, 32⟩
  target := ⟨[-13, -16], [27, 33], [45, 1], 208, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_2797_rr_w0_0 ++ lg00AdvLow_0_2797_rr_w0_1 ++ lg00AdvLow_0_2797_rr_w0_2 ++
      lg00AdvLow_0_2797_rr_w0_3)]

def lg00AdvLow_0_2798_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [49, 1], 209, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 209, 32⟩
  target := ⟨[-14, -18], [29, 37], [49, 1], 209, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_2798_rr_w0_0 ++ lg00AdvLow_0_2798_rr_w0_1 ++ lg00AdvLow_0_2798_rr_w0_2 ++
      lg00AdvLow_0_2798_rr_w0_3)]

def lg00AdvLow_1_5_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [46, 1], 200, 32⟩
  lb := ⟨[-10, -13], [22, 26], [46, 1], 200, 32⟩
  target := ⟨[-13, -18], [29, 36], [46, 1], 200, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_5_0_ir_w0_0 ++ lg00AdvLow_1_5_0_ir_w0_1 ++ lg00AdvLow_1_5_0_ir_w0_2 ++
      lg00AdvLow_1_5_0_ir_w0_3)]

def lg00AdvLow_1_5_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [46, 1], 200, 32⟩
  lb := ⟨[-10, -13], [22, 26], [46, 1], 200, 32⟩
  target := ⟨[-13, -19], [29, 37], [46, 1], 200, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_5_1_ir_w0_0 ++ lg00AdvLow_1_5_1_ir_w0_1 ++ lg00AdvLow_1_5_1_ir_w0_2 ++
      lg00AdvLow_1_5_1_ir_w0_3)]

def lg00AdvLow_1_6_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 201, 32⟩
  lb := ⟨[-11, -12], [22, 27], [47, 1], 201, 32⟩
  target := ⟨[-15, -17], [30, 37], [47, 1], 201, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_6_0_ir_w0_0 ++ lg00AdvLow_1_6_0_ir_w0_1 ++ lg00AdvLow_1_6_0_ir_w0_2 ++
      lg00AdvLow_1_6_0_ir_w0_3)]

def lg00AdvLow_1_6_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 201, 32⟩
  lb := ⟨[-11, -12], [22, 27], [47, 1], 201, 32⟩
  target := ⟨[-15, -18], [30, 38], [47, 1], 201, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_6_1_ir_w0_0 ++ lg00AdvLow_1_6_1_ir_w0_1 ++ lg00AdvLow_1_6_1_ir_w0_2 ++
      lg00AdvLow_1_6_1_ir_w0_3)]

def lg00AdvLow_1_4_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-10, -15], [23, 29], [49, 1], 202, 32⟩
  target := ⟨[-15, -21], [33, 40], [49, 1], 202, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_4_0_ir_w0_0 ++ lg00AdvLow_1_4_0_ir_w0_1 ++ lg00AdvLow_1_4_0_ir_w0_2 ++
      lg00AdvLow_1_4_0_ir_w0_3)]

def lg00AdvLow_1_4_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-10, -15], [23, 29], [49, 1], 202, 32⟩
  target := ⟨[-14, -21], [32, 41], [49, 1], 202, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_4_1_ir_w0_0 ++ lg00AdvLow_1_4_1_ir_w0_1 ++ lg00AdvLow_1_4_1_ir_w0_2 ++
      lg00AdvLow_1_4_1_ir_w0_3)]

def lg00AdvLow_1_7_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 30], [50, 1], 202, 32⟩
  target := ⟨[-17, -18], [33, 40], [50, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_7_0_ir_w0_0 ++ lg00AdvLow_1_7_0_ir_w0_1 ++ lg00AdvLow_1_7_0_ir_w0_2 ++
      lg00AdvLow_1_7_0_ir_w0_3)]

def lg00AdvLow_1_7_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 30], [50, 1], 202, 32⟩
  target := ⟨[-17, -19], [33, 42], [50, 1], 202, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_1_7_1_ir_w0_0 ++ lg00AdvLow_1_7_1_ir_w0_1 ++ lg00AdvLow_1_7_1_ir_w0_2 ++
      lg00AdvLow_1_7_1_ir_w0_3)]

def lg00AdvLow_0_3617_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 185, 32⟩
  target := ⟨[-10, -14], [21, 29], [49, 1], 185, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_3617_rr_w0_0 ++ lg00AdvLow_0_3617_rr_w0_1 ++ lg00AdvLow_0_3617_rr_w0_2 ++
      lg00AdvLow_0_3617_rr_w0_3)]

def lg00AdvLow_0_3618_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 185, 32⟩
  target := ⟨[-10, -14], [21, 29], [49, 1], 185, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_3618_ri_w0_0 ++ lg00AdvLow_0_3618_ri_w0_1 ++ lg00AdvLow_0_3618_ri_w0_2 ++
      lg00AdvLow_0_3618_ri_w0_3)]

def lg00AdvLow_0_3619_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 185, 32⟩
  target := ⟨[-10, -14], [21, 29], [49, 1], 185, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_3619_ri_w0_0 ++ lg00AdvLow_0_3619_ri_w0_1 ++ lg00AdvLow_0_3619_ri_w0_2 ++
      lg00AdvLow_0_3619_ri_w0_3)]

def lg00AdvLow_0_3621_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 185, 32⟩
  target := ⟨[-10, -14], [21, 29], [49, 1], 185, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_3621_rr_w0_0 ++ lg00AdvLow_0_3621_rr_w0_1 ++ lg00AdvLow_0_3621_rr_w0_2 ++
      lg00AdvLow_0_3621_rr_w0_3)]

def lg00AdvLow_0_3622_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 185, 32⟩
  target := ⟨[-10, -14], [21, 29], [49, 1], 185, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_3622_rr_w0_0 ++ lg00AdvLow_0_3622_rr_w0_1 ++ lg00AdvLow_0_3622_rr_w0_2 ++
      lg00AdvLow_0_3622_rr_w0_3)]

def lg00AdvLow_0_3624_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 185, 32⟩
  target := ⟨[-10, -14], [21, 29], [49, 1], 185, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_3624_rr_w0_0 ++ lg00AdvLow_0_3624_rr_w0_1 ++ lg00AdvLow_0_3624_rr_w0_2 ++
      lg00AdvLow_0_3624_rr_w0_3)]

def lg00AdvLow_0_3625_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 185, 32⟩
  target := ⟨[-10, -15], [21, 31], [49, 1], 185, 32⟩
  scale := 141
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_3625_rr_w0_0 ++ lg00AdvLow_0_3625_rr_w0_1 ++ lg00AdvLow_0_3625_rr_w0_2 ++
      lg00AdvLow_0_3625_rr_w0_3)]

def lg00AdvLow_0_3674_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 184, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 184, 32⟩
  target := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_3674_rr_w0_0 ++ lg00AdvLow_0_3674_rr_w0_1 ++ lg00AdvLow_0_3674_rr_w0_2)]

def lg00AdvLow_1_3_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-11, -17], [25, 32], [52, 1], 203, 32⟩
  target := ⟨[-15, -23], [34, 43], [52, 1], 203, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_3_0_ir_w0_0 ++ lg00AdvLow_1_3_0_ir_w0_1 ++ lg00AdvLow_1_3_0_ir_w0_2 ++
      lg00AdvLow_1_3_0_ir_w0_3)]

def lg00AdvLow_1_3_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-11, -17], [25, 32], [52, 1], 203, 32⟩
  target := ⟨[-15, -23], [34, 43], [52, 1], 203, 32⟩
  scale := 139
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_3_1_ir_w0_0 ++ lg00AdvLow_1_3_1_ir_w0_1 ++ lg00AdvLow_1_3_1_ir_w0_2 ++
      lg00AdvLow_1_3_1_ir_w0_3)]

def lg00AdvLow_1_8_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-14, -14], [26, 32], [52, 1], 203, 32⟩
  target := ⟨[-18, -19], [34, 43], [52, 1], 203, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_8_0_ir_w0_0 ++ lg00AdvLow_1_8_0_ir_w0_1 ++ lg00AdvLow_1_8_0_ir_w0_2 ++
      lg00AdvLow_1_8_0_ir_w0_3)]

def lg00AdvLow_1_8_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-14, -14], [26, 32], [52, 1], 203, 32⟩
  target := ⟨[-18, -20], [34, 44], [52, 1], 203, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_8_1_ir_w0_0 ++ lg00AdvLow_1_8_1_ir_w0_1 ++ lg00AdvLow_1_8_1_ir_w0_2 ++
      lg00AdvLow_1_8_1_ir_w0_3)]

def lg00AdvLow_0_4482_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 184, 32⟩
  lb := ⟨[-11, -14], [23, 29], [47, 1], 184, 32⟩
  target := ⟨[-9, -13], [19, 27], [47, 1], 184, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_4482_rr_w0_0 ++ lg00AdvLow_0_4482_rr_w0_1 ++ lg00AdvLow_0_4482_rr_w0_2 ++
      lg00AdvLow_0_4482_rr_w0_3)]

def lg00AdvLow_0_4483_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 184, 32⟩
  lb := ⟨[-11, -14], [23, 29], [47, 1], 184, 32⟩
  target := ⟨[-9, -13], [19, 27], [47, 1], 184, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_4483_ri_w0_0 ++ lg00AdvLow_0_4483_ri_w0_1 ++ lg00AdvLow_0_4483_ri_w0_2 ++
      lg00AdvLow_0_4483_ri_w0_3)]

def lg00AdvLow_0_4484_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 184, 32⟩
  lb := ⟨[-11, -14], [23, 29], [47, 1], 184, 32⟩
  target := ⟨[-10, -14], [21, 29], [47, 1], 184, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_4484_ri_w0_0 ++ lg00AdvLow_0_4484_ri_w0_1 ++ lg00AdvLow_0_4484_ri_w0_2 ++
      lg00AdvLow_0_4484_ri_w0_3)]

def lg00AdvLow_0_4485_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 188, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 188, 32⟩
  target := ⟨[-10, -15], [21, 31], [49, 1], 188, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_4485_rr_w0_0 ++ lg00AdvLow_0_4485_rr_w0_1 ++ lg00AdvLow_0_4485_rr_w0_2 ++
      lg00AdvLow_0_4485_rr_w0_3)]

def lg00AdvLow_0_4486_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 184, 32⟩
  lb := ⟨[-11, -14], [23, 29], [47, 1], 184, 32⟩
  target := ⟨[-9, -13], [19, 27], [47, 1], 184, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_4486_rr_w0_0 ++ lg00AdvLow_0_4486_rr_w0_1 ++ lg00AdvLow_0_4486_rr_w0_2 ++
      lg00AdvLow_0_4486_rr_w0_3)]

def lg00AdvLow_0_4487_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 184, 32⟩
  lb := ⟨[-11, -14], [23, 29], [47, 1], 184, 32⟩
  target := ⟨[-10, -14], [21, 29], [47, 1], 184, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_4487_rr_w0_0 ++ lg00AdvLow_0_4487_rr_w0_1 ++ lg00AdvLow_0_4487_rr_w0_2 ++
      lg00AdvLow_0_4487_rr_w0_3)]

def lg00AdvLow_0_4488_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 188, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 188, 32⟩
  target := ⟨[-10, -15], [21, 31], [49, 1], 188, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_4488_ri_w0_0 ++ lg00AdvLow_0_4488_ri_w0_1 ++ lg00AdvLow_0_4488_ri_w0_2 ++
      lg00AdvLow_0_4488_ri_w0_3)]

def lg00AdvLow_0_4489_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 184, 32⟩
  lb := ⟨[-11, -14], [23, 29], [47, 1], 184, 32⟩
  target := ⟨[-10, -14], [21, 29], [47, 1], 184, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_4489_rr_w0_0 ++ lg00AdvLow_0_4489_rr_w0_1 ++ lg00AdvLow_0_4489_rr_w0_2 ++
      lg00AdvLow_0_4489_rr_w0_3)]

def lg00AdvLow_0_4490_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 184, 32⟩
  lb := ⟨[-11, -14], [23, 29], [47, 1], 184, 32⟩
  target := ⟨[-10, -15], [21, 31], [47, 1], 184, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_4490_rr_w0_0 ++ lg00AdvLow_0_4490_rr_w0_1 ++ lg00AdvLow_0_4490_rr_w0_2 ++
      lg00AdvLow_0_4490_rr_w0_3)]

def lg00AdvLow_0_4491_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 188, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 188, 32⟩
  target := ⟨[-10, -16], [21, 33], [49, 1], 188, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_4491_ri_w0_0 ++ lg00AdvLow_0_4491_ri_w0_1 ++ lg00AdvLow_0_4491_ri_w0_2 ++
      lg00AdvLow_0_4491_ri_w0_3)]

def lg00AdvLow_0_4492_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 188, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 188, 32⟩
  target := ⟨[-10, -15], [21, 31], [49, 1], 188, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_4492_ri_w0_0 ++ lg00AdvLow_0_4492_ri_w0_1 ++ lg00AdvLow_0_4492_ri_w0_2 ++
      lg00AdvLow_0_4492_ri_w0_3)]

def lg00AdvLow_0_4493_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 188, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 188, 32⟩
  target := ⟨[-10, -16], [21, 33], [49, 1], 188, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_4493_ri_w0_0 ++ lg00AdvLow_0_4493_ri_w0_1 ++ lg00AdvLow_0_4493_ri_w0_2 ++
      lg00AdvLow_0_4493_ri_w0_3)]

def lg00AdvLow_1_15_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [46, 1], 200, 32⟩
  lb := ⟨[-10, -13], [21, 26], [46, 1], 200, 32⟩
  target := ⟨[-14, -18], [30, 36], [46, 1], 200, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_15_0_ir_w0_0 ++ lg00AdvLow_1_15_0_ir_w0_1 ++ lg00AdvLow_1_15_0_ir_w0_2 ++
      lg00AdvLow_1_15_0_ir_w0_3)]

def lg00AdvLow_1_15_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [46, 1], 200, 32⟩
  lb := ⟨[-10, -13], [21, 26], [46, 1], 200, 32⟩
  target := ⟨[-14, -18], [30, 37], [46, 1], 200, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_15_1_ir_w0_0 ++ lg00AdvLow_1_15_1_ir_w0_1 ++ lg00AdvLow_1_15_1_ir_w0_2 ++
      lg00AdvLow_1_15_1_ir_w0_3)]

def lg00AdvLow_1_16_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 201, 32⟩
  lb := ⟨[-11, -12], [22, 27], [47, 1], 201, 32⟩
  target := ⟨[-15, -18], [31, 38], [47, 1], 201, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_16_0_ir_w0_0 ++ lg00AdvLow_1_16_0_ir_w0_1 ++ lg00AdvLow_1_16_0_ir_w0_2 ++
      lg00AdvLow_1_16_0_ir_w0_3)]

def lg00AdvLow_1_16_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 201, 32⟩
  lb := ⟨[-11, -12], [22, 27], [47, 1], 201, 32⟩
  target := ⟨[-15, -18], [30, 38], [47, 1], 201, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_16_1_ir_w0_0 ++ lg00AdvLow_1_16_1_ir_w0_1 ++ lg00AdvLow_1_16_1_ir_w0_2 ++
      lg00AdvLow_1_16_1_ir_w0_3)]

def lg00AdvLow_0_5089_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 184, 32⟩
  target := ⟨[-9, -12], [19, 25], [49, 1], 184, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_5089_rr_w0_0 ++ lg00AdvLow_0_5089_rr_w0_1 ++ lg00AdvLow_0_5089_rr_w0_2 ++
      lg00AdvLow_0_5089_rr_w0_3)]

def lg00AdvLow_0_5090_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 184, 32⟩
  target := ⟨[-9, -12], [19, 25], [49, 1], 184, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_5090_ri_w0_0 ++ lg00AdvLow_0_5090_ri_w0_1 ++ lg00AdvLow_0_5090_ri_w0_2 ++
      lg00AdvLow_0_5090_ri_w0_3)]

def lg00AdvLow_0_5091_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 184, 32⟩
  target := ⟨[-9, -12], [19, 25], [49, 1], 184, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_5091_ri_w0_0 ++ lg00AdvLow_0_5091_ri_w0_1 ++ lg00AdvLow_0_5091_ri_w0_2 ++
      lg00AdvLow_0_5091_ri_w0_3)]

def lg00AdvLow_0_5093_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 184, 32⟩
  target := ⟨[-10, -12], [21, 25], [49, 1], 184, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_5093_rr_w0_0 ++ lg00AdvLow_0_5093_rr_w0_1 ++ lg00AdvLow_0_5093_rr_w0_2 ++
      lg00AdvLow_0_5093_rr_w0_3)]

def lg00AdvLow_0_5094_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 184, 32⟩
  target := ⟨[-9, -12], [19, 25], [49, 1], 184, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_5094_rr_w0_0 ++ lg00AdvLow_0_5094_rr_w0_1 ++ lg00AdvLow_0_5094_rr_w0_2 ++
      lg00AdvLow_0_5094_rr_w0_3)]

def lg00AdvLow_0_5096_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 184, 32⟩
  target := ⟨[-9, -12], [19, 25], [49, 1], 184, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_5096_rr_w0_0 ++ lg00AdvLow_0_5096_rr_w0_1 ++ lg00AdvLow_0_5096_rr_w0_2 ++
      lg00AdvLow_0_5096_rr_w0_3)]

def lg00AdvLow_0_5097_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 184, 32⟩
  target := ⟨[-9, -12], [19, 25], [49, 1], 184, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_5097_rr_w0_0 ++ lg00AdvLow_0_5097_rr_w0_1 ++ lg00AdvLow_0_5097_rr_w0_2 ++
      lg00AdvLow_0_5097_rr_w0_3)]

def lg00AdvLow_0_5150_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 185, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 185, 32⟩
  target := ⟨[-8, -10], [17, 21], [41, 1], 185, 32⟩
  scale := 143
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_5150_rr_w0_0 ++ lg00AdvLow_0_5150_rr_w0_1 ++ lg00AdvLow_0_5150_rr_w0_2)]

def lg00AdvLow_1_14_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-11, -15], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-15, -21], [33, 41], [49, 1], 202, 32⟩
  scale := 140
  outLog := 136
  rounded :=
    [(lg00AdvLow_1_14_0_ir_w0_0 ++ lg00AdvLow_1_14_0_ir_w0_1 ++ lg00AdvLow_1_14_0_ir_w0_2 ++
      lg00AdvLow_1_14_0_ir_w0_3)]

def lg00AdvLow_1_14_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-11, -15], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-15, -21], [33, 41], [49, 1], 202, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_14_1_ir_w0_0 ++ lg00AdvLow_1_14_1_ir_w0_1 ++ lg00AdvLow_1_14_1_ir_w0_2 ++
      lg00AdvLow_1_14_1_ir_w0_3)]

def lg00AdvLow_1_17_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-17, -18], [33, 41], [50, 1], 203, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_17_0_ir_w0_0 ++ lg00AdvLow_1_17_0_ir_w0_1 ++ lg00AdvLow_1_17_0_ir_w0_2 ++
      lg00AdvLow_1_17_0_ir_w0_3)]

def lg00AdvLow_1_17_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-17, -18], [33, 41], [50, 1], 203, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_17_1_ir_w0_0 ++ lg00AdvLow_1_17_1_ir_w0_1 ++ lg00AdvLow_1_17_1_ir_w0_2 ++
      lg00AdvLow_1_17_1_ir_w0_3)]

def lg00AdvLow_0_6228_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 182, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 182, 32⟩
  target := ⟨[-10, -14], [21, 29], [47, 1], 182, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_6228_rr_w0_0 ++ lg00AdvLow_0_6228_rr_w0_1 ++ lg00AdvLow_0_6228_rr_w0_2 ++
      lg00AdvLow_0_6228_rr_w0_3)]

def lg00AdvLow_0_6229_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 182, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 182, 32⟩
  target := ⟨[-11, -14], [23, 29], [47, 1], 182, 32⟩
  scale := 141
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_6229_ri_w0_0 ++ lg00AdvLow_0_6229_ri_w0_1 ++ lg00AdvLow_0_6229_ri_w0_2 ++
      lg00AdvLow_0_6229_ri_w0_3)]

def lg00AdvLow_0_6230_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 183, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 183, 32⟩
  target := ⟨[-11, -14], [23, 29], [47, 1], 183, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_6230_ri_w0_0 ++ lg00AdvLow_0_6230_ri_w0_1 ++ lg00AdvLow_0_6230_ri_w0_2 ++
      lg00AdvLow_0_6230_ri_w0_3)]

def lg00AdvLow_0_6231_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 184, 32⟩
  target := ⟨[-10, -14], [21, 29], [49, 1], 184, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_6231_rr_w0_0 ++ lg00AdvLow_0_6231_rr_w0_1 ++ lg00AdvLow_0_6231_rr_w0_2 ++
      lg00AdvLow_0_6231_rr_w0_3)]

def lg00AdvLow_0_6232_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 185, 32⟩
  target := ⟨[-10, -13], [21, 27], [49, 1], 185, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_6232_rr_w0_0 ++ lg00AdvLow_0_6232_rr_w0_1 ++ lg00AdvLow_0_6232_rr_w0_2 ++
      lg00AdvLow_0_6232_rr_w0_3)]

def lg00AdvLow_0_6233_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 182, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 182, 32⟩
  target := ⟨[-11, -14], [23, 29], [47, 1], 182, 32⟩
  scale := 141
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_6233_rr_w0_0 ++ lg00AdvLow_0_6233_rr_w0_1 ++ lg00AdvLow_0_6233_rr_w0_2 ++
      lg00AdvLow_0_6233_rr_w0_3)]

def lg00AdvLow_0_6234_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 183, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 183, 32⟩
  target := ⟨[-11, -14], [23, 29], [47, 1], 183, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_6234_rr_w0_0 ++ lg00AdvLow_0_6234_rr_w0_1 ++ lg00AdvLow_0_6234_rr_w0_2 ++
      lg00AdvLow_0_6234_rr_w0_3)]

def lg00AdvLow_0_6235_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 184, 32⟩
  target := ⟨[-11, -14], [23, 29], [49, 1], 184, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_6235_ri_w0_0 ++ lg00AdvLow_0_6235_ri_w0_1 ++ lg00AdvLow_0_6235_ri_w0_2 ++
      lg00AdvLow_0_6235_ri_w0_3)]

def lg00AdvLow_0_6236_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 185, 32⟩
  target := ⟨[-11, -13], [23, 27], [49, 1], 185, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_6236_ri_w0_0 ++ lg00AdvLow_0_6236_ri_w0_1 ++ lg00AdvLow_0_6236_ri_w0_2 ++
      lg00AdvLow_0_6236_ri_w0_3)]

def lg00AdvLow_0_6237_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 183, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 183, 32⟩
  target := ⟨[-11, -14], [23, 29], [47, 1], 183, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_6237_rr_w0_0 ++ lg00AdvLow_0_6237_rr_w0_1 ++ lg00AdvLow_0_6237_rr_w0_2 ++
      lg00AdvLow_0_6237_rr_w0_3)]

def lg00AdvLow_0_6238_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [47, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [47, 1], 184, 32⟩
  target := ⟨[-11, -15], [23, 31], [47, 1], 184, 32⟩
  scale := 141
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_6238_rr_w0_0 ++ lg00AdvLow_0_6238_rr_w0_1 ++ lg00AdvLow_0_6238_rr_w0_2 ++
      lg00AdvLow_0_6238_rr_w0_3)]

def lg00AdvLow_0_6239_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 185, 32⟩
  target := ⟨[-11, -15], [23, 31], [49, 1], 185, 32⟩
  scale := 141
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_6239_ri_w0_0 ++ lg00AdvLow_0_6239_ri_w0_1 ++ lg00AdvLow_0_6239_ri_w0_2 ++
      lg00AdvLow_0_6239_ri_w0_3)]

def lg00AdvLow_0_6240_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 186, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 186, 32⟩
  target := ⟨[-11, -14], [23, 29], [49, 1], 186, 32⟩
  scale := 141
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_6240_ri_w0_0 ++ lg00AdvLow_0_6240_ri_w0_1 ++ lg00AdvLow_0_6240_ri_w0_2 ++
      lg00AdvLow_0_6240_ri_w0_3)]

def lg00AdvLow_0_6241_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 184, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 184, 32⟩
  target := ⟨[-11, -14], [23, 29], [49, 1], 184, 32⟩
  scale := 141
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_6241_ri_w0_0 ++ lg00AdvLow_0_6241_ri_w0_1 ++ lg00AdvLow_0_6241_ri_w0_2 ++
      lg00AdvLow_0_6241_ri_w0_3)]

def lg00AdvLow_0_6242_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 185, 32⟩
  target := ⟨[-11, -15], [23, 31], [49, 1], 185, 32⟩
  scale := 141
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_6242_ri_w0_0 ++ lg00AdvLow_0_6242_ri_w0_1 ++ lg00AdvLow_0_6242_ri_w0_2 ++
      lg00AdvLow_0_6242_ri_w0_3)]

def lg00AdvLow_0_6244_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 185, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 185, 32⟩
  target := ⟨[-11, -13], [23, 27], [49, 1], 185, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_6244_ri_w0_0 ++ lg00AdvLow_0_6244_ri_w0_1 ++ lg00AdvLow_0_6244_ri_w0_2 ++
      lg00AdvLow_0_6244_ri_w0_3)]

def lg00AdvLow_0_6245_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 186, 32⟩
  lb := ⟨[-13, -14], [27, 29], [49, 1], 186, 32⟩
  target := ⟨[-11, -14], [23, 29], [49, 1], 186, 32⟩
  scale := 141
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_6245_ri_w0_0 ++ lg00AdvLow_0_6245_ri_w0_1 ++ lg00AdvLow_0_6245_ri_w0_2 ++
      lg00AdvLow_0_6245_ri_w0_3)]

def lg00AdvLow_0_6350_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [41, 1], 186, 32⟩
  lb := ⟨[-7, -10], [15, 21], [41, 1], 186, 32⟩
  target := ⟨[-8, -8], [17, 17], [41, 1], 186, 32⟩
  scale := 142
  outLog := 139
  rounded :=
    [(lg00AdvLow_0_6350_rr_w0_0 ++ lg00AdvLow_0_6350_rr_w0_1 ++ lg00AdvLow_0_6350_rr_w0_2)]

def lg00AdvLow_1_21_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [45, 1], 199, 32⟩
  lb := ⟨[-10, -12], [22, 25], [45, 1], 199, 32⟩
  target := ⟨[-15, -18], [31, 37], [45, 1], 199, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_1_21_0_ir_w0_0 ++ lg00AdvLow_1_21_0_ir_w0_1 ++ lg00AdvLow_1_21_0_ir_w0_2 ++
      lg00AdvLow_1_21_0_ir_w0_3)]

def lg00AdvLow_1_21_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [45, 1], 199, 32⟩
  lb := ⟨[-10, -12], [22, 25], [45, 1], 199, 32⟩
  target := ⟨[-15, -18], [31, 37], [45, 1], 199, 32⟩
  scale := 140
  outLog := 138
  rounded :=
    [(lg00AdvLow_1_21_1_ir_w0_0 ++ lg00AdvLow_1_21_1_ir_w0_1 ++ lg00AdvLow_1_21_1_ir_w0_2 ++
      lg00AdvLow_1_21_1_ir_w0_3)]

def lg00AdvLow_1_22_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [48, 1], 202, 32⟩
  lb := ⟨[-11, -13], [23, 28], [48, 1], 202, 32⟩
  target := ⟨[-15, -17], [31, 37], [48, 1], 202, 32⟩
  scale := 140
  outLog := 139
  rounded :=
    [(lg00AdvLow_1_22_0_ir_w0_0 ++ lg00AdvLow_1_22_0_ir_w0_1 ++ lg00AdvLow_1_22_0_ir_w0_2 ++
      lg00AdvLow_1_22_0_ir_w0_3)]

def lg00AdvLow_1_22_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [48, 1], 202, 32⟩
  lb := ⟨[-11, -13], [23, 28], [48, 1], 202, 32⟩
  target := ⟨[-16, -18], [32, 39], [48, 1], 202, 32⟩
  scale := 140
  outLog := 137
  rounded :=
    [(lg00AdvLow_1_22_1_ir_w0_0 ++ lg00AdvLow_1_22_1_ir_w0_1 ++ lg00AdvLow_1_22_1_ir_w0_2 ++
      lg00AdvLow_1_22_1_ir_w0_3)]

def lg00AdvLow_0_7158_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 178, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 178, 32⟩
  target := ⟨[-9, -10], [19, 21], [45, 1], 178, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7158_rr_w0_0 ++ lg00AdvLow_0_7158_rr_w0_1 ++ lg00AdvLow_0_7158_rr_w0_2 ++
      lg00AdvLow_0_7158_rr_w0_3)]

def lg00AdvLow_0_7159_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 178, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 178, 32⟩
  target := ⟨[-10, -10], [21, 21], [45, 1], 178, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7159_ri_w0_0 ++ lg00AdvLow_0_7159_ri_w0_1 ++ lg00AdvLow_0_7159_ri_w0_2 ++
      lg00AdvLow_0_7159_ri_w0_3)]

def lg00AdvLow_0_7160_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 178, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 178, 32⟩
  target := ⟨[-9, -10], [19, 21], [45, 1], 178, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7160_ri_w0_0 ++ lg00AdvLow_0_7160_ri_w0_1 ++ lg00AdvLow_0_7160_ri_w0_2 ++
      lg00AdvLow_0_7160_ri_w0_3)]

def lg00AdvLow_0_7161_rr : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 182, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 182, 32⟩
  target := ⟨[-10, -11], [21, 23], [49, 1], 182, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7161_rr_w0_0 ++ lg00AdvLow_0_7161_rr_w0_1 ++ lg00AdvLow_0_7161_rr_w0_2 ++
      lg00AdvLow_0_7161_rr_w0_3)]

def lg00AdvLow_0_7162_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 179, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 179, 32⟩
  target := ⟨[-10, -10], [21, 21], [45, 1], 179, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7162_rr_w0_0 ++ lg00AdvLow_0_7162_rr_w0_1 ++ lg00AdvLow_0_7162_rr_w0_2 ++
      lg00AdvLow_0_7162_rr_w0_3)]

def lg00AdvLow_0_7163_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 178, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 178, 32⟩
  target := ⟨[-10, -10], [21, 21], [45, 1], 178, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7163_rr_w0_0 ++ lg00AdvLow_0_7163_rr_w0_1 ++ lg00AdvLow_0_7163_rr_w0_2 ++
      lg00AdvLow_0_7163_rr_w0_3)]

def lg00AdvLow_0_7164_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 182, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 182, 32⟩
  target := ⟨[-10, -11], [21, 23], [49, 1], 182, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_7164_ri_w0_0 ++ lg00AdvLow_0_7164_ri_w0_1 ++ lg00AdvLow_0_7164_ri_w0_2 ++
      lg00AdvLow_0_7164_ri_w0_3)]

def lg00AdvLow_0_7165_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 178, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 178, 32⟩
  target := ⟨[-10, -10], [21, 21], [45, 1], 178, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7165_rr_w0_0 ++ lg00AdvLow_0_7165_rr_w0_1 ++ lg00AdvLow_0_7165_rr_w0_2 ++
      lg00AdvLow_0_7165_rr_w0_3)]

def lg00AdvLow_0_7166_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [45, 1], 178, 32⟩
  lb := ⟨[-14, -14], [29, 29], [45, 1], 178, 32⟩
  target := ⟨[-9, -10], [19, 21], [45, 1], 178, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7166_rr_w0_0 ++ lg00AdvLow_0_7166_rr_w0_1 ++ lg00AdvLow_0_7166_rr_w0_2 ++
      lg00AdvLow_0_7166_rr_w0_3)]

def lg00AdvLow_0_7167_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 182, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 182, 32⟩
  target := ⟨[-10, -11], [21, 23], [49, 1], 182, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7167_ri_w0_0 ++ lg00AdvLow_0_7167_ri_w0_1 ++ lg00AdvLow_0_7167_ri_w0_2 ++
      lg00AdvLow_0_7167_ri_w0_3)]

def lg00AdvLow_0_7168_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 182, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 182, 32⟩
  target := ⟨[-10, -11], [21, 23], [49, 1], 182, 32⟩
  scale := 141
  outLog := 138
  rounded :=
    [(lg00AdvLow_0_7168_ri_w0_0 ++ lg00AdvLow_0_7168_ri_w0_1 ++ lg00AdvLow_0_7168_ri_w0_2 ++
      lg00AdvLow_0_7168_ri_w0_3)]

def lg00AdvLow_0_7169_ri : PackedAdvice where
  la := ⟨[-7, -10], [15, 21], [49, 1], 182, 32⟩
  lb := ⟨[-14, -14], [29, 29], [49, 1], 182, 32⟩
  target := ⟨[-10, -11], [21, 23], [49, 1], 182, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7169_ri_w0_0 ++ lg00AdvLow_0_7169_ri_w0_1 ++ lg00AdvLow_0_7169_ri_w0_2 ++
      lg00AdvLow_0_7169_ri_w0_3)]

def lg00AdvLow_0_7230_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [52, 1], 176, 32⟩
  lb := ⟨[-10, -12], [21, 26], [52, 1], 176, 32⟩
  target := ⟨[-8, -8], [17, 17], [52, 1], 176, 32⟩
  scale := 143
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7230_ri_w0_0 ++ lg00AdvLow_0_7230_ri_w0_1 ++ lg00AdvLow_0_7230_ri_w0_2 ++
      lg00AdvLow_0_7230_ri_w0_3)]

def lg00AdvLow_0_7231_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [52, 1], 176, 32⟩
  lb := ⟨[-10, -12], [21, 26], [52, 1], 176, 32⟩
  target := ⟨[-8, -10], [17, 21], [52, 1], 176, 32⟩
  scale := 143
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_7231_ri_w0_0 ++ lg00AdvLow_0_7231_ri_w0_1 ++ lg00AdvLow_0_7231_ri_w0_2 ++
      lg00AdvLow_0_7231_ri_w0_3)]

def lg00AdvLow_0_7232_rr : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [53, 1], 177, 32⟩
  lb := ⟨[-10, -13], [21, 27], [53, 1], 177, 32⟩
  target := ⟨[-8, -8], [17, 17], [53, 1], 177, 32⟩
  scale := 143
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7232_rr_w0_0 ++ lg00AdvLow_0_7232_rr_w0_1 ++ lg00AdvLow_0_7232_rr_w0_2 ++
      lg00AdvLow_0_7232_rr_w0_3)]

def lg00AdvLow_0_7233_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 176, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 176, 32⟩
  target := ⟨[-8, -10], [17, 21], [55, 1], 176, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7233_rr_w0_0 ++ lg00AdvLow_0_7233_rr_w0_1 ++ lg00AdvLow_0_7233_rr_w0_2 ++
      lg00AdvLow_0_7233_rr_w0_3)]

def lg00AdvLow_0_7235_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [53, 1], 178, 32⟩
  lb := ⟨[-10, -13], [21, 27], [53, 1], 178, 32⟩
  target := ⟨[-8, -10], [17, 21], [53, 1], 178, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7235_rr_w0_0 ++ lg00AdvLow_0_7235_rr_w0_1 ++ lg00AdvLow_0_7235_rr_w0_2 ++
      lg00AdvLow_0_7235_rr_w0_3)]

def lg00AdvLow_0_7236_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 179, 32⟩
  lb := ⟨[-11, -14], [23, 29], [55, 1], 179, 32⟩
  target := ⟨[-9, -11], [19, 23], [55, 1], 179, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7236_rr_w0_0 ++ lg00AdvLow_0_7236_rr_w0_1 ++ lg00AdvLow_0_7236_rr_w0_2 ++
      lg00AdvLow_0_7236_rr_w0_3)]

def lg00AdvLow_0_7238_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [51, 1], 175, 32⟩
  lb := ⟨[-10, -12], [21, 25], [51, 1], 175, 32⟩
  target := ⟨[-8, -9], [17, 19], [51, 1], 175, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7238_rr_w0_0 ++ lg00AdvLow_0_7238_rr_w0_1 ++ lg00AdvLow_0_7238_rr_w0_2 ++
      lg00AdvLow_0_7238_rr_w0_3)]

def lg00AdvLow_0_7239_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [51, 1], 175, 32⟩
  lb := ⟨[-10, -12], [21, 25], [51, 1], 175, 32⟩
  target := ⟨[-8, -10], [17, 21], [51, 1], 175, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7239_rr_w0_0 ++ lg00AdvLow_0_7239_rr_w0_1 ++ lg00AdvLow_0_7239_rr_w0_2 ++
      lg00AdvLow_0_7239_rr_w0_3)]

def lg00AdvLow_0_7240_ri : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [52, 1], 177, 32⟩
  lb := ⟨[-10, -12], [21, 26], [52, 1], 177, 32⟩
  target := ⟨[-8, -9], [17, 19], [52, 1], 177, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7240_ri_w0_0 ++ lg00AdvLow_0_7240_ri_w0_1 ++ lg00AdvLow_0_7240_ri_w0_2 ++
      lg00AdvLow_0_7240_ri_w0_3)]

def lg00AdvLow_0_7241_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 176, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 176, 32⟩
  target := ⟨[-9, -11], [19, 23], [55, 1], 176, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_7241_ri_w0_0 ++ lg00AdvLow_0_7241_ri_w0_1 ++ lg00AdvLow_0_7241_ri_w0_2 ++
      lg00AdvLow_0_7241_ri_w0_3)]

def lg00AdvLow_0_7243_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [52, 1], 178, 32⟩
  lb := ⟨[-10, -12], [21, 26], [52, 1], 178, 32⟩
  target := ⟨[-9, -11], [19, 23], [52, 1], 178, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_7243_ri_w0_0 ++ lg00AdvLow_0_7243_ri_w0_1 ++ lg00AdvLow_0_7243_ri_w0_2 ++
      lg00AdvLow_0_7243_ri_w0_3)]

def lg00AdvLow_0_7244_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 179, 32⟩
  lb := ⟨[-11, -14], [23, 29], [55, 1], 179, 32⟩
  target := ⟨[-9, -11], [19, 23], [55, 1], 179, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7244_ri_w0_0 ++ lg00AdvLow_0_7244_ri_w0_1 ++ lg00AdvLow_0_7244_ri_w0_2 ++
      lg00AdvLow_0_7244_ri_w0_3)]

def lg00AdvLow_0_7246_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [51, 1], 175, 32⟩
  lb := ⟨[-10, -12], [21, 25], [51, 1], 175, 32⟩
  target := ⟨[-8, -10], [17, 21], [51, 1], 175, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7246_rr_w0_0 ++ lg00AdvLow_0_7246_rr_w0_1 ++ lg00AdvLow_0_7246_rr_w0_2 ++
      lg00AdvLow_0_7246_rr_w0_3)]

def lg00AdvLow_0_7247_rr : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [51, 1], 175, 32⟩
  lb := ⟨[-10, -12], [21, 25], [51, 1], 175, 32⟩
  target := ⟨[-8, -11], [17, 23], [51, 1], 175, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7247_rr_w0_0 ++ lg00AdvLow_0_7247_rr_w0_1 ++ lg00AdvLow_0_7247_rr_w0_2 ++
      lg00AdvLow_0_7247_rr_w0_3)]

def lg00AdvLow_0_7248_ri : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [52, 1], 177, 32⟩
  lb := ⟨[-10, -12], [21, 26], [52, 1], 177, 32⟩
  target := ⟨[-8, -10], [17, 21], [52, 1], 177, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7248_ri_w0_0 ++ lg00AdvLow_0_7248_ri_w0_1 ++ lg00AdvLow_0_7248_ri_w0_2 ++
      lg00AdvLow_0_7248_ri_w0_3)]

def lg00AdvLow_0_7249_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 176, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 176, 32⟩
  target := ⟨[-8, -11], [17, 23], [55, 1], 176, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7249_ri_w0_0 ++ lg00AdvLow_0_7249_ri_w0_1 ++ lg00AdvLow_0_7249_ri_w0_2 ++
      lg00AdvLow_0_7249_ri_w0_3)]

def lg00AdvLow_0_7251_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [52, 1], 178, 32⟩
  lb := ⟨[-10, -12], [21, 26], [52, 1], 178, 32⟩
  target := ⟨[-9, -11], [19, 23], [52, 1], 178, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7251_ri_w0_0 ++ lg00AdvLow_0_7251_ri_w0_1 ++ lg00AdvLow_0_7251_ri_w0_2 ++
      lg00AdvLow_0_7251_ri_w0_3)]

def lg00AdvLow_0_7252_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 179, 32⟩
  lb := ⟨[-11, -14], [23, 29], [55, 1], 179, 32⟩
  target := ⟨[-9, -12], [19, 25], [55, 1], 179, 32⟩
  scale := 142
  outLog := 136
  rounded :=
    [(lg00AdvLow_0_7252_ri_w0_0 ++ lg00AdvLow_0_7252_ri_w0_1 ++ lg00AdvLow_0_7252_ri_w0_2 ++
      lg00AdvLow_0_7252_ri_w0_3)]

def lg00AdvLow_0_7254_ri : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [52, 1], 177, 32⟩
  lb := ⟨[-10, -12], [21, 26], [52, 1], 177, 32⟩
  target := ⟨[-8, -9], [17, 19], [52, 1], 177, 32⟩
  scale := 142
  outLog := 137
  rounded :=
    [(lg00AdvLow_0_7254_ri_w0_0 ++ lg00AdvLow_0_7254_ri_w0_1 ++ lg00AdvLow_0_7254_ri_w0_2 ++
      lg00AdvLow_0_7254_ri_w0_3)]

def lg00AdvLow_0_7255_ri : PackedAdvice where
  la := ⟨[-11, -13], [23, 27], [55, 1], 176, 32⟩
  lb := ⟨[-13, -14], [27, 29], [55, 1], 176, 32⟩
  target := ⟨[-9, -11], [19, 23], [55, 1], 176, 32⟩
  scale := 142
  outLog := 135
  rounded :=
    [(lg00AdvLow_0_7255_ri_w0_0 ++ lg00AdvLow_0_7255_ri_w0_1 ++ lg00AdvLow_0_7255_ri_w0_2 ++
      lg00AdvLow_0_7255_ri_w0_3)]


end KAM.LG00Cert
