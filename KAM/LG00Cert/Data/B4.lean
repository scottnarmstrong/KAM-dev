/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Format
public import KAM.LG00Cert.Data.Leaves
public import KAM.LG00Cert.Data.B3

/-!
# LG00 advice records and books, part 4 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

noncomputable def lg00AdvLow_0_3624_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 251, 32⟩
  lb := ⟨[-22, -24], [45, 49], [93, 1], 251, 32⟩
  target := ⟨[-12, -16], [25, 33], [93, 1], 251, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_3624_rr_w0_0 ++ lg00AdvLow_0_3624_rr_w0_1 ++ lg00AdvLow_0_3624_rr_w0_2 ++
      lg00AdvLow_0_3624_rr_w0_3 ++ lg00AdvLow_0_3624_rr_w0_4 ++ lg00AdvLow_0_3624_rr_w0_5 ++
      lg00AdvLow_0_3624_rr_w0_6), (lg00AdvLow_0_3624_rr_w1_0 ++ lg00AdvLow_0_3624_rr_w1_1 ++
      lg00AdvLow_0_3624_rr_w1_2 ++ lg00AdvLow_0_3624_rr_w1_3 ++ lg00AdvLow_0_3624_rr_w1_4 ++
      lg00AdvLow_0_3624_rr_w1_5 ++ lg00AdvLow_0_3624_rr_w1_6), (lg00AdvLow_0_3624_rr_w2_0 ++
      lg00AdvLow_0_3624_rr_w2_1 ++ lg00AdvLow_0_3624_rr_w2_2 ++ lg00AdvLow_0_3624_rr_w2_3 ++
      lg00AdvLow_0_3624_rr_w2_4 ++ lg00AdvLow_0_3624_rr_w2_5 ++ lg00AdvLow_0_3624_rr_w2_6)]

noncomputable def lg00AdvLow_0_3625_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 251, 32⟩
  lb := ⟨[-22, -24], [45, 49], [93, 1], 251, 32⟩
  target := ⟨[-12, -17], [25, 35], [93, 1], 251, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_3625_rr_w0_0 ++ lg00AdvLow_0_3625_rr_w0_1 ++ lg00AdvLow_0_3625_rr_w0_2 ++
      lg00AdvLow_0_3625_rr_w0_3 ++ lg00AdvLow_0_3625_rr_w0_4 ++ lg00AdvLow_0_3625_rr_w0_5 ++
      lg00AdvLow_0_3625_rr_w0_6), (lg00AdvLow_0_3625_rr_w1_0 ++ lg00AdvLow_0_3625_rr_w1_1 ++
      lg00AdvLow_0_3625_rr_w1_2 ++ lg00AdvLow_0_3625_rr_w1_3 ++ lg00AdvLow_0_3625_rr_w1_4 ++
      lg00AdvLow_0_3625_rr_w1_5 ++ lg00AdvLow_0_3625_rr_w1_6), (lg00AdvLow_0_3625_rr_w2_0 ++
      lg00AdvLow_0_3625_rr_w2_1 ++ lg00AdvLow_0_3625_rr_w2_2 ++ lg00AdvLow_0_3625_rr_w2_3 ++
      lg00AdvLow_0_3625_rr_w2_4 ++ lg00AdvLow_0_3625_rr_w2_5 ++ lg00AdvLow_0_3625_rr_w2_6)]

noncomputable def lg00AdvLow_0_3674_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [89, 1], 250, 32⟩
  lb := ⟨[-17, -22], [35, 45], [89, 1], 250, 32⟩
  target := ⟨[-9, -11], [19, 23], [89, 1], 250, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_3674_rr_w0_0 ++ lg00AdvLow_0_3674_rr_w0_1 ++ lg00AdvLow_0_3674_rr_w0_2 ++
      lg00AdvLow_0_3674_rr_w0_3 ++ lg00AdvLow_0_3674_rr_w0_4 ++ lg00AdvLow_0_3674_rr_w0_5 ++
      lg00AdvLow_0_3674_rr_w0_6), (lg00AdvLow_0_3674_rr_w1_0 ++ lg00AdvLow_0_3674_rr_w1_1 ++
      lg00AdvLow_0_3674_rr_w1_2 ++ lg00AdvLow_0_3674_rr_w1_3 ++ lg00AdvLow_0_3674_rr_w1_4 ++
      lg00AdvLow_0_3674_rr_w1_5 ++ lg00AdvLow_0_3674_rr_w1_6), (lg00AdvLow_0_3674_rr_w2_0 ++
      lg00AdvLow_0_3674_rr_w2_1 ++ lg00AdvLow_0_3674_rr_w2_2 ++ lg00AdvLow_0_3674_rr_w2_3 ++
      lg00AdvLow_0_3674_rr_w2_4 ++ lg00AdvLow_0_3674_rr_w2_5 ++ lg00AdvLow_0_3674_rr_w2_6)]

noncomputable def lg00AdvLow_1_3_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-23, -33], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-16, -26], [38, 46], [113, 1], 269, 32⟩
  scale := 203
  outLog := 196
  rounded :=
    [(lg00AdvLow_1_3_0_ir_w0_0 ++ lg00AdvLow_1_3_0_ir_w0_1 ++ lg00AdvLow_1_3_0_ir_w0_2 ++
      lg00AdvLow_1_3_0_ir_w0_3 ++ lg00AdvLow_1_3_0_ir_w0_4 ++ lg00AdvLow_1_3_0_ir_w0_5 ++
      lg00AdvLow_1_3_0_ir_w0_6 ++ lg00AdvLow_1_3_0_ir_w0_7 ++ lg00AdvLow_1_3_0_ir_w0_8),
      (lg00AdvLow_1_3_0_ir_w1_0 ++ lg00AdvLow_1_3_0_ir_w1_1 ++ lg00AdvLow_1_3_0_ir_w1_2 ++
      lg00AdvLow_1_3_0_ir_w1_3 ++ lg00AdvLow_1_3_0_ir_w1_4 ++ lg00AdvLow_1_3_0_ir_w1_5 ++
      lg00AdvLow_1_3_0_ir_w1_6 ++ lg00AdvLow_1_3_0_ir_w1_7 ++ lg00AdvLow_1_3_0_ir_w1_8),
      (lg00AdvLow_1_3_0_ir_w2_0 ++ lg00AdvLow_1_3_0_ir_w2_1 ++ lg00AdvLow_1_3_0_ir_w2_2 ++
      lg00AdvLow_1_3_0_ir_w2_3 ++ lg00AdvLow_1_3_0_ir_w2_4 ++ lg00AdvLow_1_3_0_ir_w2_5 ++
      lg00AdvLow_1_3_0_ir_w2_6 ++ lg00AdvLow_1_3_0_ir_w2_7 ++ lg00AdvLow_1_3_0_ir_w2_8)]

noncomputable def lg00AdvLow_1_3_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-23, -33], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-15, -26], [36, 46], [113, 1], 269, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_3_1_ir_w0_0 ++ lg00AdvLow_1_3_1_ir_w0_1 ++ lg00AdvLow_1_3_1_ir_w0_2 ++
      lg00AdvLow_1_3_1_ir_w0_3 ++ lg00AdvLow_1_3_1_ir_w0_4 ++ lg00AdvLow_1_3_1_ir_w0_5 ++
      lg00AdvLow_1_3_1_ir_w0_6 ++ lg00AdvLow_1_3_1_ir_w0_7 ++ lg00AdvLow_1_3_1_ir_w0_8),
      (lg00AdvLow_1_3_1_ir_w1_0 ++ lg00AdvLow_1_3_1_ir_w1_1 ++ lg00AdvLow_1_3_1_ir_w1_2 ++
      lg00AdvLow_1_3_1_ir_w1_3 ++ lg00AdvLow_1_3_1_ir_w1_4 ++ lg00AdvLow_1_3_1_ir_w1_5 ++
      lg00AdvLow_1_3_1_ir_w1_6 ++ lg00AdvLow_1_3_1_ir_w1_7 ++ lg00AdvLow_1_3_1_ir_w1_8),
      (lg00AdvLow_1_3_1_ir_w2_0 ++ lg00AdvLow_1_3_1_ir_w2_1 ++ lg00AdvLow_1_3_1_ir_w2_2 ++
      lg00AdvLow_1_3_1_ir_w2_3 ++ lg00AdvLow_1_3_1_ir_w2_4 ++ lg00AdvLow_1_3_1_ir_w2_5 ++
      lg00AdvLow_1_3_1_ir_w2_6 ++ lg00AdvLow_1_3_1_ir_w2_7 ++ lg00AdvLow_1_3_1_ir_w2_8)]

noncomputable def lg00AdvLow_1_8_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [114, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 64], [114, 1], 269, 32⟩
  target := ⟨[-21, -21], [39, 48], [114, 1], 269, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_8_0_ir_w0_0 ++ lg00AdvLow_1_8_0_ir_w0_1 ++ lg00AdvLow_1_8_0_ir_w0_2 ++
      lg00AdvLow_1_8_0_ir_w0_3 ++ lg00AdvLow_1_8_0_ir_w0_4 ++ lg00AdvLow_1_8_0_ir_w0_5 ++
      lg00AdvLow_1_8_0_ir_w0_6 ++ lg00AdvLow_1_8_0_ir_w0_7 ++ lg00AdvLow_1_8_0_ir_w0_8),
      (lg00AdvLow_1_8_0_ir_w1_0 ++ lg00AdvLow_1_8_0_ir_w1_1 ++ lg00AdvLow_1_8_0_ir_w1_2 ++
      lg00AdvLow_1_8_0_ir_w1_3 ++ lg00AdvLow_1_8_0_ir_w1_4 ++ lg00AdvLow_1_8_0_ir_w1_5 ++
      lg00AdvLow_1_8_0_ir_w1_6 ++ lg00AdvLow_1_8_0_ir_w1_7 ++ lg00AdvLow_1_8_0_ir_w1_8),
      (lg00AdvLow_1_8_0_ir_w2_0 ++ lg00AdvLow_1_8_0_ir_w2_1 ++ lg00AdvLow_1_8_0_ir_w2_2 ++
      lg00AdvLow_1_8_0_ir_w2_3 ++ lg00AdvLow_1_8_0_ir_w2_4 ++ lg00AdvLow_1_8_0_ir_w2_5 ++
      lg00AdvLow_1_8_0_ir_w2_6 ++ lg00AdvLow_1_8_0_ir_w2_7 ++ lg00AdvLow_1_8_0_ir_w2_8)]

noncomputable def lg00AdvLow_1_8_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [114, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 64], [114, 1], 269, 32⟩
  target := ⟨[-21, -22], [40, 50], [114, 1], 269, 32⟩
  scale := 203
  outLog := 196
  rounded :=
    [(lg00AdvLow_1_8_1_ir_w0_0 ++ lg00AdvLow_1_8_1_ir_w0_1 ++ lg00AdvLow_1_8_1_ir_w0_2 ++
      lg00AdvLow_1_8_1_ir_w0_3 ++ lg00AdvLow_1_8_1_ir_w0_4 ++ lg00AdvLow_1_8_1_ir_w0_5 ++
      lg00AdvLow_1_8_1_ir_w0_6 ++ lg00AdvLow_1_8_1_ir_w0_7 ++ lg00AdvLow_1_8_1_ir_w0_8),
      (lg00AdvLow_1_8_1_ir_w1_0 ++ lg00AdvLow_1_8_1_ir_w1_1 ++ lg00AdvLow_1_8_1_ir_w1_2 ++
      lg00AdvLow_1_8_1_ir_w1_3 ++ lg00AdvLow_1_8_1_ir_w1_4 ++ lg00AdvLow_1_8_1_ir_w1_5 ++
      lg00AdvLow_1_8_1_ir_w1_6 ++ lg00AdvLow_1_8_1_ir_w1_7 ++ lg00AdvLow_1_8_1_ir_w1_8),
      (lg00AdvLow_1_8_1_ir_w2_0 ++ lg00AdvLow_1_8_1_ir_w2_1 ++ lg00AdvLow_1_8_1_ir_w2_2 ++
      lg00AdvLow_1_8_1_ir_w2_3 ++ lg00AdvLow_1_8_1_ir_w2_4 ++ lg00AdvLow_1_8_1_ir_w2_5 ++
      lg00AdvLow_1_8_1_ir_w2_6 ++ lg00AdvLow_1_8_1_ir_w2_7 ++ lg00AdvLow_1_8_1_ir_w2_8)]

noncomputable def lg00AdvLow_0_4482_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 248, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 248, 32⟩
  target := ⟨[-9, -15], [20, 29], [67, 1], 248, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_4482_rr_w0_0 ++ lg00AdvLow_0_4482_rr_w0_1 ++ lg00AdvLow_0_4482_rr_w0_2 ++
      lg00AdvLow_0_4482_rr_w0_3 ++ lg00AdvLow_0_4482_rr_w0_4), (lg00AdvLow_0_4482_rr_w1_0 ++
      lg00AdvLow_0_4482_rr_w1_1 ++ lg00AdvLow_0_4482_rr_w1_2 ++ lg00AdvLow_0_4482_rr_w1_3 ++
      lg00AdvLow_0_4482_rr_w1_4)]

noncomputable def lg00AdvLow_0_4483_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 248, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 248, 32⟩
  target := ⟨[-9, -15], [20, 29], [67, 1], 248, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_4483_ri_w0_0 ++ lg00AdvLow_0_4483_ri_w0_1 ++ lg00AdvLow_0_4483_ri_w0_2 ++
      lg00AdvLow_0_4483_ri_w0_3 ++ lg00AdvLow_0_4483_ri_w0_4), (lg00AdvLow_0_4483_ri_w1_0 ++
      lg00AdvLow_0_4483_ri_w1_1 ++ lg00AdvLow_0_4483_ri_w1_2 ++ lg00AdvLow_0_4483_ri_w1_3 ++
      lg00AdvLow_0_4483_ri_w1_4)]

noncomputable def lg00AdvLow_0_4484_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 248, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 248, 32⟩
  target := ⟨[-10, -15], [21, 30], [67, 1], 248, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_4484_ri_w0_0 ++ lg00AdvLow_0_4484_ri_w0_1 ++ lg00AdvLow_0_4484_ri_w0_2 ++
      lg00AdvLow_0_4484_ri_w0_3 ++ lg00AdvLow_0_4484_ri_w0_4), (lg00AdvLow_0_4484_ri_w1_0 ++
      lg00AdvLow_0_4484_ri_w1_1 ++ lg00AdvLow_0_4484_ri_w1_2 ++ lg00AdvLow_0_4484_ri_w1_3 ++
      lg00AdvLow_0_4484_ri_w1_4)]

noncomputable def lg00AdvLow_0_4485_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 254, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 254, 32⟩
  target := ⟨[-12, -18], [25, 37], [93, 1], 254, 32⟩
  scale := 205
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_4485_rr_w0_0 ++ lg00AdvLow_0_4485_rr_w0_1 ++ lg00AdvLow_0_4485_rr_w0_2 ++
      lg00AdvLow_0_4485_rr_w0_3 ++ lg00AdvLow_0_4485_rr_w0_4 ++ lg00AdvLow_0_4485_rr_w0_5 ++
      lg00AdvLow_0_4485_rr_w0_6), (lg00AdvLow_0_4485_rr_w1_0 ++ lg00AdvLow_0_4485_rr_w1_1 ++
      lg00AdvLow_0_4485_rr_w1_2 ++ lg00AdvLow_0_4485_rr_w1_3 ++ lg00AdvLow_0_4485_rr_w1_4 ++
      lg00AdvLow_0_4485_rr_w1_5 ++ lg00AdvLow_0_4485_rr_w1_6), (lg00AdvLow_0_4485_rr_w2_0 ++
      lg00AdvLow_0_4485_rr_w2_1 ++ lg00AdvLow_0_4485_rr_w2_2 ++ lg00AdvLow_0_4485_rr_w2_3 ++
      lg00AdvLow_0_4485_rr_w2_4 ++ lg00AdvLow_0_4485_rr_w2_5 ++ lg00AdvLow_0_4485_rr_w2_6)]

noncomputable def lg00AdvLow_0_4486_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 248, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 248, 32⟩
  target := ⟨[-9, -15], [20, 29], [67, 1], 248, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_4486_rr_w0_0 ++ lg00AdvLow_0_4486_rr_w0_1 ++ lg00AdvLow_0_4486_rr_w0_2 ++
      lg00AdvLow_0_4486_rr_w0_3 ++ lg00AdvLow_0_4486_rr_w0_4), (lg00AdvLow_0_4486_rr_w1_0 ++
      lg00AdvLow_0_4486_rr_w1_1 ++ lg00AdvLow_0_4486_rr_w1_2 ++ lg00AdvLow_0_4486_rr_w1_3 ++
      lg00AdvLow_0_4486_rr_w1_4)]

noncomputable def lg00AdvLow_0_4487_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 248, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 248, 32⟩
  target := ⟨[-10, -15], [21, 30], [67, 1], 248, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_4487_rr_w0_0 ++ lg00AdvLow_0_4487_rr_w0_1 ++ lg00AdvLow_0_4487_rr_w0_2 ++
      lg00AdvLow_0_4487_rr_w0_3 ++ lg00AdvLow_0_4487_rr_w0_4), (lg00AdvLow_0_4487_rr_w1_0 ++
      lg00AdvLow_0_4487_rr_w1_1 ++ lg00AdvLow_0_4487_rr_w1_2 ++ lg00AdvLow_0_4487_rr_w1_3 ++
      lg00AdvLow_0_4487_rr_w1_4)]

noncomputable def lg00AdvLow_0_4488_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 254, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 254, 32⟩
  target := ⟨[-12, -18], [25, 37], [93, 1], 254, 32⟩
  scale := 205
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_4488_ri_w0_0 ++ lg00AdvLow_0_4488_ri_w0_1 ++ lg00AdvLow_0_4488_ri_w0_2 ++
      lg00AdvLow_0_4488_ri_w0_3 ++ lg00AdvLow_0_4488_ri_w0_4 ++ lg00AdvLow_0_4488_ri_w0_5 ++
      lg00AdvLow_0_4488_ri_w0_6), (lg00AdvLow_0_4488_ri_w1_0 ++ lg00AdvLow_0_4488_ri_w1_1 ++
      lg00AdvLow_0_4488_ri_w1_2 ++ lg00AdvLow_0_4488_ri_w1_3 ++ lg00AdvLow_0_4488_ri_w1_4 ++
      lg00AdvLow_0_4488_ri_w1_5 ++ lg00AdvLow_0_4488_ri_w1_6), (lg00AdvLow_0_4488_ri_w2_0 ++
      lg00AdvLow_0_4488_ri_w2_1 ++ lg00AdvLow_0_4488_ri_w2_2 ++ lg00AdvLow_0_4488_ri_w2_3 ++
      lg00AdvLow_0_4488_ri_w2_4 ++ lg00AdvLow_0_4488_ri_w2_5 ++ lg00AdvLow_0_4488_ri_w2_6)]

noncomputable def lg00AdvLow_0_4489_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 248, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 248, 32⟩
  target := ⟨[-10, -15], [21, 30], [67, 1], 248, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_4489_rr_w0_0 ++ lg00AdvLow_0_4489_rr_w0_1 ++ lg00AdvLow_0_4489_rr_w0_2 ++
      lg00AdvLow_0_4489_rr_w0_3 ++ lg00AdvLow_0_4489_rr_w0_4), (lg00AdvLow_0_4489_rr_w1_0 ++
      lg00AdvLow_0_4489_rr_w1_1 ++ lg00AdvLow_0_4489_rr_w1_2 ++ lg00AdvLow_0_4489_rr_w1_3 ++
      lg00AdvLow_0_4489_rr_w1_4)]

noncomputable def lg00AdvLow_0_4490_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 248, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 248, 32⟩
  target := ⟨[-12, -17], [25, 35], [67, 1], 248, 32⟩
  scale := 205
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_4490_rr_w0_0 ++ lg00AdvLow_0_4490_rr_w0_1 ++ lg00AdvLow_0_4490_rr_w0_2 ++
      lg00AdvLow_0_4490_rr_w0_3 ++ lg00AdvLow_0_4490_rr_w0_4), (lg00AdvLow_0_4490_rr_w1_0 ++
      lg00AdvLow_0_4490_rr_w1_1 ++ lg00AdvLow_0_4490_rr_w1_2 ++ lg00AdvLow_0_4490_rr_w1_3 ++
      lg00AdvLow_0_4490_rr_w1_4)]

noncomputable def lg00AdvLow_0_4491_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 254, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 254, 32⟩
  target := ⟨[-13, -19], [27, 39], [93, 1], 254, 32⟩
  scale := 205
  outLog := 196
  rounded :=
    [(lg00AdvLow_0_4491_ri_w0_0 ++ lg00AdvLow_0_4491_ri_w0_1 ++ lg00AdvLow_0_4491_ri_w0_2 ++
      lg00AdvLow_0_4491_ri_w0_3 ++ lg00AdvLow_0_4491_ri_w0_4 ++ lg00AdvLow_0_4491_ri_w0_5 ++
      lg00AdvLow_0_4491_ri_w0_6), (lg00AdvLow_0_4491_ri_w1_0 ++ lg00AdvLow_0_4491_ri_w1_1 ++
      lg00AdvLow_0_4491_ri_w1_2 ++ lg00AdvLow_0_4491_ri_w1_3 ++ lg00AdvLow_0_4491_ri_w1_4 ++
      lg00AdvLow_0_4491_ri_w1_5 ++ lg00AdvLow_0_4491_ri_w1_6), (lg00AdvLow_0_4491_ri_w2_0 ++
      lg00AdvLow_0_4491_ri_w2_1 ++ lg00AdvLow_0_4491_ri_w2_2 ++ lg00AdvLow_0_4491_ri_w2_3 ++
      lg00AdvLow_0_4491_ri_w2_4 ++ lg00AdvLow_0_4491_ri_w2_5 ++ lg00AdvLow_0_4491_ri_w2_6)]

noncomputable def lg00AdvLow_0_4492_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 254, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 254, 32⟩
  target := ⟨[-12, -18], [25, 37], [93, 1], 254, 32⟩
  scale := 205
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_4492_ri_w0_0 ++ lg00AdvLow_0_4492_ri_w0_1 ++ lg00AdvLow_0_4492_ri_w0_2 ++
      lg00AdvLow_0_4492_ri_w0_3 ++ lg00AdvLow_0_4492_ri_w0_4 ++ lg00AdvLow_0_4492_ri_w0_5 ++
      lg00AdvLow_0_4492_ri_w0_6), (lg00AdvLow_0_4492_ri_w1_0 ++ lg00AdvLow_0_4492_ri_w1_1 ++
      lg00AdvLow_0_4492_ri_w1_2 ++ lg00AdvLow_0_4492_ri_w1_3 ++ lg00AdvLow_0_4492_ri_w1_4 ++
      lg00AdvLow_0_4492_ri_w1_5 ++ lg00AdvLow_0_4492_ri_w1_6), (lg00AdvLow_0_4492_ri_w2_0 ++
      lg00AdvLow_0_4492_ri_w2_1 ++ lg00AdvLow_0_4492_ri_w2_2 ++ lg00AdvLow_0_4492_ri_w2_3 ++
      lg00AdvLow_0_4492_ri_w2_4 ++ lg00AdvLow_0_4492_ri_w2_5 ++ lg00AdvLow_0_4492_ri_w2_6)]

noncomputable def lg00AdvLow_0_4493_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 254, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 254, 32⟩
  target := ⟨[-13, -19], [27, 39], [93, 1], 254, 32⟩
  scale := 205
  outLog := 196
  rounded :=
    [(lg00AdvLow_0_4493_ri_w0_0 ++ lg00AdvLow_0_4493_ri_w0_1 ++ lg00AdvLow_0_4493_ri_w0_2 ++
      lg00AdvLow_0_4493_ri_w0_3 ++ lg00AdvLow_0_4493_ri_w0_4 ++ lg00AdvLow_0_4493_ri_w0_5 ++
      lg00AdvLow_0_4493_ri_w0_6), (lg00AdvLow_0_4493_ri_w1_0 ++ lg00AdvLow_0_4493_ri_w1_1 ++
      lg00AdvLow_0_4493_ri_w1_2 ++ lg00AdvLow_0_4493_ri_w1_3 ++ lg00AdvLow_0_4493_ri_w1_4 ++
      lg00AdvLow_0_4493_ri_w1_5 ++ lg00AdvLow_0_4493_ri_w1_6), (lg00AdvLow_0_4493_ri_w2_0 ++
      lg00AdvLow_0_4493_ri_w2_1 ++ lg00AdvLow_0_4493_ri_w2_2 ++ lg00AdvLow_0_4493_ri_w2_3 ++
      lg00AdvLow_0_4493_ri_w2_4 ++ lg00AdvLow_0_4493_ri_w2_5 ++ lg00AdvLow_0_4493_ri_w2_6)]

noncomputable def lg00AdvLow_1_15_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 266, 32⟩
  lb := ⟨[-22, -29], [46, 58], [108, 1], 266, 32⟩
  target := ⟨[-16, -21], [34, 42], [108, 1], 266, 32⟩
  scale := 203
  outLog := 198
  rounded :=
    [(lg00AdvLow_1_15_0_ir_w0_0 ++ lg00AdvLow_1_15_0_ir_w0_1 ++ lg00AdvLow_1_15_0_ir_w0_2 ++
      lg00AdvLow_1_15_0_ir_w0_3 ++ lg00AdvLow_1_15_0_ir_w0_4 ++ lg00AdvLow_1_15_0_ir_w0_5 ++
      lg00AdvLow_1_15_0_ir_w0_6 ++ lg00AdvLow_1_15_0_ir_w0_7), (lg00AdvLow_1_15_0_ir_w1_0 ++
      lg00AdvLow_1_15_0_ir_w1_1 ++ lg00AdvLow_1_15_0_ir_w1_2 ++ lg00AdvLow_1_15_0_ir_w1_3 ++
      lg00AdvLow_1_15_0_ir_w1_4 ++ lg00AdvLow_1_15_0_ir_w1_5 ++ lg00AdvLow_1_15_0_ir_w1_6 ++
      lg00AdvLow_1_15_0_ir_w1_7), (lg00AdvLow_1_15_0_ir_w2_0 ++ lg00AdvLow_1_15_0_ir_w2_1 ++
      lg00AdvLow_1_15_0_ir_w2_2 ++ lg00AdvLow_1_15_0_ir_w2_3 ++ lg00AdvLow_1_15_0_ir_w2_4 ++
      lg00AdvLow_1_15_0_ir_w2_5 ++ lg00AdvLow_1_15_0_ir_w2_6 ++ lg00AdvLow_1_15_0_ir_w2_7)]

noncomputable def lg00AdvLow_1_15_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 266, 32⟩
  lb := ⟨[-22, -29], [46, 58], [108, 1], 266, 32⟩
  target := ⟨[-16, -22], [34, 44], [108, 1], 266, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_15_1_ir_w0_0 ++ lg00AdvLow_1_15_1_ir_w0_1 ++ lg00AdvLow_1_15_1_ir_w0_2 ++
      lg00AdvLow_1_15_1_ir_w0_3 ++ lg00AdvLow_1_15_1_ir_w0_4 ++ lg00AdvLow_1_15_1_ir_w0_5 ++
      lg00AdvLow_1_15_1_ir_w0_6 ++ lg00AdvLow_1_15_1_ir_w0_7), (lg00AdvLow_1_15_1_ir_w1_0 ++
      lg00AdvLow_1_15_1_ir_w1_1 ++ lg00AdvLow_1_15_1_ir_w1_2 ++ lg00AdvLow_1_15_1_ir_w1_3 ++
      lg00AdvLow_1_15_1_ir_w1_4 ++ lg00AdvLow_1_15_1_ir_w1_5 ++ lg00AdvLow_1_15_1_ir_w1_6 ++
      lg00AdvLow_1_15_1_ir_w1_7), (lg00AdvLow_1_15_1_ir_w2_0 ++ lg00AdvLow_1_15_1_ir_w2_1 ++
      lg00AdvLow_1_15_1_ir_w2_2 ++ lg00AdvLow_1_15_1_ir_w2_3 ++ lg00AdvLow_1_15_1_ir_w2_4 ++
      lg00AdvLow_1_15_1_ir_w2_5 ++ lg00AdvLow_1_15_1_ir_w2_6 ++ lg00AdvLow_1_15_1_ir_w2_7)]

noncomputable def lg00AdvLow_1_16_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 267, 32⟩
  lb := ⟨[-23, -27], [46, 58], [108, 1], 267, 32⟩
  target := ⟨[-17, -20], [34, 43], [108, 1], 267, 32⟩
  scale := 203
  outLog := 198
  rounded :=
    [(lg00AdvLow_1_16_0_ir_w0_0 ++ lg00AdvLow_1_16_0_ir_w0_1 ++ lg00AdvLow_1_16_0_ir_w0_2 ++
      lg00AdvLow_1_16_0_ir_w0_3 ++ lg00AdvLow_1_16_0_ir_w0_4 ++ lg00AdvLow_1_16_0_ir_w0_5 ++
      lg00AdvLow_1_16_0_ir_w0_6 ++ lg00AdvLow_1_16_0_ir_w0_7), (lg00AdvLow_1_16_0_ir_w1_0 ++
      lg00AdvLow_1_16_0_ir_w1_1 ++ lg00AdvLow_1_16_0_ir_w1_2 ++ lg00AdvLow_1_16_0_ir_w1_3 ++
      lg00AdvLow_1_16_0_ir_w1_4 ++ lg00AdvLow_1_16_0_ir_w1_5 ++ lg00AdvLow_1_16_0_ir_w1_6 ++
      lg00AdvLow_1_16_0_ir_w1_7), (lg00AdvLow_1_16_0_ir_w2_0 ++ lg00AdvLow_1_16_0_ir_w2_1 ++
      lg00AdvLow_1_16_0_ir_w2_2 ++ lg00AdvLow_1_16_0_ir_w2_3 ++ lg00AdvLow_1_16_0_ir_w2_4 ++
      lg00AdvLow_1_16_0_ir_w2_5 ++ lg00AdvLow_1_16_0_ir_w2_6 ++ lg00AdvLow_1_16_0_ir_w2_7)]

noncomputable def lg00AdvLow_1_16_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 267, 32⟩
  lb := ⟨[-23, -27], [46, 58], [108, 1], 267, 32⟩
  target := ⟨[-18, -20], [35, 44], [108, 1], 267, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_16_1_ir_w0_0 ++ lg00AdvLow_1_16_1_ir_w0_1 ++ lg00AdvLow_1_16_1_ir_w0_2 ++
      lg00AdvLow_1_16_1_ir_w0_3 ++ lg00AdvLow_1_16_1_ir_w0_4 ++ lg00AdvLow_1_16_1_ir_w0_5 ++
      lg00AdvLow_1_16_1_ir_w0_6 ++ lg00AdvLow_1_16_1_ir_w0_7), (lg00AdvLow_1_16_1_ir_w1_0 ++
      lg00AdvLow_1_16_1_ir_w1_1 ++ lg00AdvLow_1_16_1_ir_w1_2 ++ lg00AdvLow_1_16_1_ir_w1_3 ++
      lg00AdvLow_1_16_1_ir_w1_4 ++ lg00AdvLow_1_16_1_ir_w1_5 ++ lg00AdvLow_1_16_1_ir_w1_6 ++
      lg00AdvLow_1_16_1_ir_w1_7), (lg00AdvLow_1_16_1_ir_w2_0 ++ lg00AdvLow_1_16_1_ir_w2_1 ++
      lg00AdvLow_1_16_1_ir_w2_2 ++ lg00AdvLow_1_16_1_ir_w2_3 ++ lg00AdvLow_1_16_1_ir_w2_4 ++
      lg00AdvLow_1_16_1_ir_w2_5 ++ lg00AdvLow_1_16_1_ir_w2_6 ++ lg00AdvLow_1_16_1_ir_w2_7)]

noncomputable def lg00AdvLow_0_5089_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 250, 32⟩
  target := ⟨[-11, -14], [23, 29], [93, 1], 250, 32⟩
  scale := 205
  outLog := 196
  rounded :=
    [(lg00AdvLow_0_5089_rr_w0_0 ++ lg00AdvLow_0_5089_rr_w0_1 ++ lg00AdvLow_0_5089_rr_w0_2 ++
      lg00AdvLow_0_5089_rr_w0_3 ++ lg00AdvLow_0_5089_rr_w0_4 ++ lg00AdvLow_0_5089_rr_w0_5 ++
      lg00AdvLow_0_5089_rr_w0_6), (lg00AdvLow_0_5089_rr_w1_0 ++ lg00AdvLow_0_5089_rr_w1_1 ++
      lg00AdvLow_0_5089_rr_w1_2 ++ lg00AdvLow_0_5089_rr_w1_3 ++ lg00AdvLow_0_5089_rr_w1_4 ++
      lg00AdvLow_0_5089_rr_w1_5 ++ lg00AdvLow_0_5089_rr_w1_6), (lg00AdvLow_0_5089_rr_w2_0 ++
      lg00AdvLow_0_5089_rr_w2_1 ++ lg00AdvLow_0_5089_rr_w2_2 ++ lg00AdvLow_0_5089_rr_w2_3 ++
      lg00AdvLow_0_5089_rr_w2_4 ++ lg00AdvLow_0_5089_rr_w2_5 ++ lg00AdvLow_0_5089_rr_w2_6)]

noncomputable def lg00AdvLow_0_5090_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 250, 32⟩
  target := ⟨[-11, -13], [23, 27], [93, 1], 250, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_5090_ri_w0_0 ++ lg00AdvLow_0_5090_ri_w0_1 ++ lg00AdvLow_0_5090_ri_w0_2 ++
      lg00AdvLow_0_5090_ri_w0_3 ++ lg00AdvLow_0_5090_ri_w0_4 ++ lg00AdvLow_0_5090_ri_w0_5 ++
      lg00AdvLow_0_5090_ri_w0_6), (lg00AdvLow_0_5090_ri_w1_0 ++ lg00AdvLow_0_5090_ri_w1_1 ++
      lg00AdvLow_0_5090_ri_w1_2 ++ lg00AdvLow_0_5090_ri_w1_3 ++ lg00AdvLow_0_5090_ri_w1_4 ++
      lg00AdvLow_0_5090_ri_w1_5 ++ lg00AdvLow_0_5090_ri_w1_6), (lg00AdvLow_0_5090_ri_w2_0 ++
      lg00AdvLow_0_5090_ri_w2_1 ++ lg00AdvLow_0_5090_ri_w2_2 ++ lg00AdvLow_0_5090_ri_w2_3 ++
      lg00AdvLow_0_5090_ri_w2_4 ++ lg00AdvLow_0_5090_ri_w2_5 ++ lg00AdvLow_0_5090_ri_w2_6)]

noncomputable def lg00AdvLow_0_5091_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 250, 32⟩
  target := ⟨[-11, -14], [23, 29], [93, 1], 250, 32⟩
  scale := 205
  outLog := 196
  rounded :=
    [(lg00AdvLow_0_5091_ri_w0_0 ++ lg00AdvLow_0_5091_ri_w0_1 ++ lg00AdvLow_0_5091_ri_w0_2 ++
      lg00AdvLow_0_5091_ri_w0_3 ++ lg00AdvLow_0_5091_ri_w0_4 ++ lg00AdvLow_0_5091_ri_w0_5 ++
      lg00AdvLow_0_5091_ri_w0_6), (lg00AdvLow_0_5091_ri_w1_0 ++ lg00AdvLow_0_5091_ri_w1_1 ++
      lg00AdvLow_0_5091_ri_w1_2 ++ lg00AdvLow_0_5091_ri_w1_3 ++ lg00AdvLow_0_5091_ri_w1_4 ++
      lg00AdvLow_0_5091_ri_w1_5 ++ lg00AdvLow_0_5091_ri_w1_6), (lg00AdvLow_0_5091_ri_w2_0 ++
      lg00AdvLow_0_5091_ri_w2_1 ++ lg00AdvLow_0_5091_ri_w2_2 ++ lg00AdvLow_0_5091_ri_w2_3 ++
      lg00AdvLow_0_5091_ri_w2_4 ++ lg00AdvLow_0_5091_ri_w2_5 ++ lg00AdvLow_0_5091_ri_w2_6)]

noncomputable def lg00AdvLow_0_5093_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 250, 32⟩
  target := ⟨[-12, -14], [25, 29], [93, 1], 250, 32⟩
  scale := 205
  outLog := 196
  rounded :=
    [(lg00AdvLow_0_5093_rr_w0_0 ++ lg00AdvLow_0_5093_rr_w0_1 ++ lg00AdvLow_0_5093_rr_w0_2 ++
      lg00AdvLow_0_5093_rr_w0_3 ++ lg00AdvLow_0_5093_rr_w0_4 ++ lg00AdvLow_0_5093_rr_w0_5 ++
      lg00AdvLow_0_5093_rr_w0_6), (lg00AdvLow_0_5093_rr_w1_0 ++ lg00AdvLow_0_5093_rr_w1_1 ++
      lg00AdvLow_0_5093_rr_w1_2 ++ lg00AdvLow_0_5093_rr_w1_3 ++ lg00AdvLow_0_5093_rr_w1_4 ++
      lg00AdvLow_0_5093_rr_w1_5 ++ lg00AdvLow_0_5093_rr_w1_6), (lg00AdvLow_0_5093_rr_w2_0 ++
      lg00AdvLow_0_5093_rr_w2_1 ++ lg00AdvLow_0_5093_rr_w2_2 ++ lg00AdvLow_0_5093_rr_w2_3 ++
      lg00AdvLow_0_5093_rr_w2_4 ++ lg00AdvLow_0_5093_rr_w2_5 ++ lg00AdvLow_0_5093_rr_w2_6)]

noncomputable def lg00AdvLow_0_5094_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 250, 32⟩
  target := ⟨[-11, -13], [23, 27], [93, 1], 250, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_5094_rr_w0_0 ++ lg00AdvLow_0_5094_rr_w0_1 ++ lg00AdvLow_0_5094_rr_w0_2 ++
      lg00AdvLow_0_5094_rr_w0_3 ++ lg00AdvLow_0_5094_rr_w0_4 ++ lg00AdvLow_0_5094_rr_w0_5 ++
      lg00AdvLow_0_5094_rr_w0_6), (lg00AdvLow_0_5094_rr_w1_0 ++ lg00AdvLow_0_5094_rr_w1_1 ++
      lg00AdvLow_0_5094_rr_w1_2 ++ lg00AdvLow_0_5094_rr_w1_3 ++ lg00AdvLow_0_5094_rr_w1_4 ++
      lg00AdvLow_0_5094_rr_w1_5 ++ lg00AdvLow_0_5094_rr_w1_6), (lg00AdvLow_0_5094_rr_w2_0 ++
      lg00AdvLow_0_5094_rr_w2_1 ++ lg00AdvLow_0_5094_rr_w2_2 ++ lg00AdvLow_0_5094_rr_w2_3 ++
      lg00AdvLow_0_5094_rr_w2_4 ++ lg00AdvLow_0_5094_rr_w2_5 ++ lg00AdvLow_0_5094_rr_w2_6)]

noncomputable def lg00AdvLow_0_5096_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 250, 32⟩
  target := ⟨[-11, -13], [23, 27], [93, 1], 250, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_5096_rr_w0_0 ++ lg00AdvLow_0_5096_rr_w0_1 ++ lg00AdvLow_0_5096_rr_w0_2 ++
      lg00AdvLow_0_5096_rr_w0_3 ++ lg00AdvLow_0_5096_rr_w0_4 ++ lg00AdvLow_0_5096_rr_w0_5 ++
      lg00AdvLow_0_5096_rr_w0_6), (lg00AdvLow_0_5096_rr_w1_0 ++ lg00AdvLow_0_5096_rr_w1_1 ++
      lg00AdvLow_0_5096_rr_w1_2 ++ lg00AdvLow_0_5096_rr_w1_3 ++ lg00AdvLow_0_5096_rr_w1_4 ++
      lg00AdvLow_0_5096_rr_w1_5 ++ lg00AdvLow_0_5096_rr_w1_6), (lg00AdvLow_0_5096_rr_w2_0 ++
      lg00AdvLow_0_5096_rr_w2_1 ++ lg00AdvLow_0_5096_rr_w2_2 ++ lg00AdvLow_0_5096_rr_w2_3 ++
      lg00AdvLow_0_5096_rr_w2_4 ++ lg00AdvLow_0_5096_rr_w2_5 ++ lg00AdvLow_0_5096_rr_w2_6)]

noncomputable def lg00AdvLow_0_5097_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 250, 32⟩
  target := ⟨[-11, -14], [23, 29], [93, 1], 250, 32⟩
  scale := 205
  outLog := 196
  rounded :=
    [(lg00AdvLow_0_5097_rr_w0_0 ++ lg00AdvLow_0_5097_rr_w0_1 ++ lg00AdvLow_0_5097_rr_w0_2 ++
      lg00AdvLow_0_5097_rr_w0_3 ++ lg00AdvLow_0_5097_rr_w0_4 ++ lg00AdvLow_0_5097_rr_w0_5 ++
      lg00AdvLow_0_5097_rr_w0_6), (lg00AdvLow_0_5097_rr_w1_0 ++ lg00AdvLow_0_5097_rr_w1_1 ++
      lg00AdvLow_0_5097_rr_w1_2 ++ lg00AdvLow_0_5097_rr_w1_3 ++ lg00AdvLow_0_5097_rr_w1_4 ++
      lg00AdvLow_0_5097_rr_w1_5 ++ lg00AdvLow_0_5097_rr_w1_6), (lg00AdvLow_0_5097_rr_w2_0 ++
      lg00AdvLow_0_5097_rr_w2_1 ++ lg00AdvLow_0_5097_rr_w2_2 ++ lg00AdvLow_0_5097_rr_w2_3 ++
      lg00AdvLow_0_5097_rr_w2_4 ++ lg00AdvLow_0_5097_rr_w2_5 ++ lg00AdvLow_0_5097_rr_w2_6)]

noncomputable def lg00AdvLow_0_5150_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [89, 1], 251, 32⟩
  lb := ⟨[-17, -22], [35, 45], [89, 1], 251, 32⟩
  target := ⟨[-9, -11], [19, 23], [89, 1], 251, 32⟩
  scale := 206
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_5150_rr_w0_0 ++ lg00AdvLow_0_5150_rr_w0_1 ++ lg00AdvLow_0_5150_rr_w0_2 ++
      lg00AdvLow_0_5150_rr_w0_3 ++ lg00AdvLow_0_5150_rr_w0_4 ++ lg00AdvLow_0_5150_rr_w0_5 ++
      lg00AdvLow_0_5150_rr_w0_6), (lg00AdvLow_0_5150_rr_w1_0 ++ lg00AdvLow_0_5150_rr_w1_1 ++
      lg00AdvLow_0_5150_rr_w1_2 ++ lg00AdvLow_0_5150_rr_w1_3 ++ lg00AdvLow_0_5150_rr_w1_4 ++
      lg00AdvLow_0_5150_rr_w1_5 ++ lg00AdvLow_0_5150_rr_w1_6), (lg00AdvLow_0_5150_rr_w2_0 ++
      lg00AdvLow_0_5150_rr_w2_1 ++ lg00AdvLow_0_5150_rr_w2_2 ++ lg00AdvLow_0_5150_rr_w2_3 ++
      lg00AdvLow_0_5150_rr_w2_4 ++ lg00AdvLow_0_5150_rr_w2_5 ++ lg00AdvLow_0_5150_rr_w2_6)]

noncomputable def lg00AdvLow_1_14_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-22, -31], [48, 60], [110, 1], 268, 32⟩
  target := ⟨[-15, -24], [35, 45], [110, 1], 268, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_14_0_ir_w0_0 ++ lg00AdvLow_1_14_0_ir_w0_1 ++ lg00AdvLow_1_14_0_ir_w0_2 ++
      lg00AdvLow_1_14_0_ir_w0_3 ++ lg00AdvLow_1_14_0_ir_w0_4 ++ lg00AdvLow_1_14_0_ir_w0_5 ++
      lg00AdvLow_1_14_0_ir_w0_6 ++ lg00AdvLow_1_14_0_ir_w0_7), (lg00AdvLow_1_14_0_ir_w1_0 ++
      lg00AdvLow_1_14_0_ir_w1_1 ++ lg00AdvLow_1_14_0_ir_w1_2 ++ lg00AdvLow_1_14_0_ir_w1_3 ++
      lg00AdvLow_1_14_0_ir_w1_4 ++ lg00AdvLow_1_14_0_ir_w1_5 ++ lg00AdvLow_1_14_0_ir_w1_6 ++
      lg00AdvLow_1_14_0_ir_w1_7), (lg00AdvLow_1_14_0_ir_w2_0 ++ lg00AdvLow_1_14_0_ir_w2_1 ++
      lg00AdvLow_1_14_0_ir_w2_2 ++ lg00AdvLow_1_14_0_ir_w2_3 ++ lg00AdvLow_1_14_0_ir_w2_4 ++
      lg00AdvLow_1_14_0_ir_w2_5 ++ lg00AdvLow_1_14_0_ir_w2_6 ++ lg00AdvLow_1_14_0_ir_w2_7)]

noncomputable def lg00AdvLow_1_14_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-22, -31], [48, 60], [110, 1], 268, 32⟩
  target := ⟨[-15, -24], [35, 45], [110, 1], 268, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_14_1_ir_w0_0 ++ lg00AdvLow_1_14_1_ir_w0_1 ++ lg00AdvLow_1_14_1_ir_w0_2 ++
      lg00AdvLow_1_14_1_ir_w0_3 ++ lg00AdvLow_1_14_1_ir_w0_4 ++ lg00AdvLow_1_14_1_ir_w0_5 ++
      lg00AdvLow_1_14_1_ir_w0_6 ++ lg00AdvLow_1_14_1_ir_w0_7), (lg00AdvLow_1_14_1_ir_w1_0 ++
      lg00AdvLow_1_14_1_ir_w1_1 ++ lg00AdvLow_1_14_1_ir_w1_2 ++ lg00AdvLow_1_14_1_ir_w1_3 ++
      lg00AdvLow_1_14_1_ir_w1_4 ++ lg00AdvLow_1_14_1_ir_w1_5 ++ lg00AdvLow_1_14_1_ir_w1_6 ++
      lg00AdvLow_1_14_1_ir_w1_7), (lg00AdvLow_1_14_1_ir_w2_0 ++ lg00AdvLow_1_14_1_ir_w2_1 ++
      lg00AdvLow_1_14_1_ir_w2_2 ++ lg00AdvLow_1_14_1_ir_w2_3 ++ lg00AdvLow_1_14_1_ir_w2_4 ++
      lg00AdvLow_1_14_1_ir_w2_5 ++ lg00AdvLow_1_14_1_ir_w2_6 ++ lg00AdvLow_1_14_1_ir_w2_7)]

noncomputable def lg00AdvLow_1_17_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [112, 1], 269, 32⟩
  lb := ⟨[-25, -29], [49, 62], [112, 1], 269, 32⟩
  target := ⟨[-19, -21], [37, 46], [112, 1], 269, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_17_0_ir_w0_0 ++ lg00AdvLow_1_17_0_ir_w0_1 ++ lg00AdvLow_1_17_0_ir_w0_2 ++
      lg00AdvLow_1_17_0_ir_w0_3 ++ lg00AdvLow_1_17_0_ir_w0_4 ++ lg00AdvLow_1_17_0_ir_w0_5 ++
      lg00AdvLow_1_17_0_ir_w0_6 ++ lg00AdvLow_1_17_0_ir_w0_7), (lg00AdvLow_1_17_0_ir_w1_0 ++
      lg00AdvLow_1_17_0_ir_w1_1 ++ lg00AdvLow_1_17_0_ir_w1_2 ++ lg00AdvLow_1_17_0_ir_w1_3 ++
      lg00AdvLow_1_17_0_ir_w1_4 ++ lg00AdvLow_1_17_0_ir_w1_5 ++ lg00AdvLow_1_17_0_ir_w1_6 ++
      lg00AdvLow_1_17_0_ir_w1_7), (lg00AdvLow_1_17_0_ir_w2_0 ++ lg00AdvLow_1_17_0_ir_w2_1 ++
      lg00AdvLow_1_17_0_ir_w2_2 ++ lg00AdvLow_1_17_0_ir_w2_3 ++ lg00AdvLow_1_17_0_ir_w2_4 ++
      lg00AdvLow_1_17_0_ir_w2_5 ++ lg00AdvLow_1_17_0_ir_w2_6 ++ lg00AdvLow_1_17_0_ir_w2_7)]

noncomputable def lg00AdvLow_1_17_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [112, 1], 269, 32⟩
  lb := ⟨[-25, -29], [49, 62], [112, 1], 269, 32⟩
  target := ⟨[-19, -21], [37, 47], [112, 1], 269, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_17_1_ir_w0_0 ++ lg00AdvLow_1_17_1_ir_w0_1 ++ lg00AdvLow_1_17_1_ir_w0_2 ++
      lg00AdvLow_1_17_1_ir_w0_3 ++ lg00AdvLow_1_17_1_ir_w0_4 ++ lg00AdvLow_1_17_1_ir_w0_5 ++
      lg00AdvLow_1_17_1_ir_w0_6 ++ lg00AdvLow_1_17_1_ir_w0_7), (lg00AdvLow_1_17_1_ir_w1_0 ++
      lg00AdvLow_1_17_1_ir_w1_1 ++ lg00AdvLow_1_17_1_ir_w1_2 ++ lg00AdvLow_1_17_1_ir_w1_3 ++
      lg00AdvLow_1_17_1_ir_w1_4 ++ lg00AdvLow_1_17_1_ir_w1_5 ++ lg00AdvLow_1_17_1_ir_w1_6 ++
      lg00AdvLow_1_17_1_ir_w1_7), (lg00AdvLow_1_17_1_ir_w2_0 ++ lg00AdvLow_1_17_1_ir_w2_1 ++
      lg00AdvLow_1_17_1_ir_w2_2 ++ lg00AdvLow_1_17_1_ir_w2_3 ++ lg00AdvLow_1_17_1_ir_w2_4 ++
      lg00AdvLow_1_17_1_ir_w2_5 ++ lg00AdvLow_1_17_1_ir_w2_6 ++ lg00AdvLow_1_17_1_ir_w2_7)]

noncomputable def lg00AdvLow_0_6228_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 246, 32⟩
  lb := ⟨[-24, -24], [49, 49], [67, 1], 246, 32⟩
  target := ⟨[-11, -14], [23, 29], [67, 1], 246, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_6228_rr_w0_0 ++ lg00AdvLow_0_6228_rr_w0_1 ++ lg00AdvLow_0_6228_rr_w0_2 ++
      lg00AdvLow_0_6228_rr_w0_3 ++ lg00AdvLow_0_6228_rr_w0_4), (lg00AdvLow_0_6228_rr_w1_0 ++
      lg00AdvLow_0_6228_rr_w1_1 ++ lg00AdvLow_0_6228_rr_w1_2 ++ lg00AdvLow_0_6228_rr_w1_3 ++
      lg00AdvLow_0_6228_rr_w1_4)]

noncomputable def lg00AdvLow_0_6229_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 246, 32⟩
  lb := ⟨[-24, -24], [49, 49], [67, 1], 246, 32⟩
  target := ⟨[-11, -14], [23, 29], [67, 1], 246, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_6229_ri_w0_0 ++ lg00AdvLow_0_6229_ri_w0_1 ++ lg00AdvLow_0_6229_ri_w0_2 ++
      lg00AdvLow_0_6229_ri_w0_3 ++ lg00AdvLow_0_6229_ri_w0_4), (lg00AdvLow_0_6229_ri_w1_0 ++
      lg00AdvLow_0_6229_ri_w1_1 ++ lg00AdvLow_0_6229_ri_w1_2 ++ lg00AdvLow_0_6229_ri_w1_3 ++
      lg00AdvLow_0_6229_ri_w1_4)]

noncomputable def lg00AdvLow_0_6230_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 247, 32⟩
  lb := ⟨[-24, -24], [49, 49], [67, 1], 247, 32⟩
  target := ⟨[-11, -15], [23, 31], [67, 1], 247, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_6230_ri_w0_0 ++ lg00AdvLow_0_6230_ri_w0_1 ++ lg00AdvLow_0_6230_ri_w0_2 ++
      lg00AdvLow_0_6230_ri_w0_3 ++ lg00AdvLow_0_6230_ri_w0_4), (lg00AdvLow_0_6230_ri_w1_0 ++
      lg00AdvLow_0_6230_ri_w1_1 ++ lg00AdvLow_0_6230_ri_w1_2 ++ lg00AdvLow_0_6230_ri_w1_3 ++
      lg00AdvLow_0_6230_ri_w1_4)]

noncomputable def lg00AdvLow_0_6231_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 250, 32⟩
  target := ⟨[-13, -16], [27, 34], [93, 1], 250, 32⟩
  scale := 205
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_6231_rr_w0_0 ++ lg00AdvLow_0_6231_rr_w0_1 ++ lg00AdvLow_0_6231_rr_w0_2 ++
      lg00AdvLow_0_6231_rr_w0_3 ++ lg00AdvLow_0_6231_rr_w0_4 ++ lg00AdvLow_0_6231_rr_w0_5 ++
      lg00AdvLow_0_6231_rr_w0_6), (lg00AdvLow_0_6231_rr_w1_0 ++ lg00AdvLow_0_6231_rr_w1_1 ++
      lg00AdvLow_0_6231_rr_w1_2 ++ lg00AdvLow_0_6231_rr_w1_3 ++ lg00AdvLow_0_6231_rr_w1_4 ++
      lg00AdvLow_0_6231_rr_w1_5 ++ lg00AdvLow_0_6231_rr_w1_6), (lg00AdvLow_0_6231_rr_w2_0 ++
      lg00AdvLow_0_6231_rr_w2_1 ++ lg00AdvLow_0_6231_rr_w2_2 ++ lg00AdvLow_0_6231_rr_w2_3 ++
      lg00AdvLow_0_6231_rr_w2_4 ++ lg00AdvLow_0_6231_rr_w2_5 ++ lg00AdvLow_0_6231_rr_w2_6)]

noncomputable def lg00AdvLow_0_6232_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 251, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 251, 32⟩
  target := ⟨[-12, -17], [25, 35], [93, 1], 251, 32⟩
  scale := 204
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_6232_rr_w0_0 ++ lg00AdvLow_0_6232_rr_w0_1 ++ lg00AdvLow_0_6232_rr_w0_2 ++
      lg00AdvLow_0_6232_rr_w0_3 ++ lg00AdvLow_0_6232_rr_w0_4 ++ lg00AdvLow_0_6232_rr_w0_5 ++
      lg00AdvLow_0_6232_rr_w0_6), (lg00AdvLow_0_6232_rr_w1_0 ++ lg00AdvLow_0_6232_rr_w1_1 ++
      lg00AdvLow_0_6232_rr_w1_2 ++ lg00AdvLow_0_6232_rr_w1_3 ++ lg00AdvLow_0_6232_rr_w1_4 ++
      lg00AdvLow_0_6232_rr_w1_5 ++ lg00AdvLow_0_6232_rr_w1_6), (lg00AdvLow_0_6232_rr_w2_0 ++
      lg00AdvLow_0_6232_rr_w2_1 ++ lg00AdvLow_0_6232_rr_w2_2 ++ lg00AdvLow_0_6232_rr_w2_3 ++
      lg00AdvLow_0_6232_rr_w2_4 ++ lg00AdvLow_0_6232_rr_w2_5 ++ lg00AdvLow_0_6232_rr_w2_6)]

noncomputable def lg00AdvLow_0_6233_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 246, 32⟩
  lb := ⟨[-24, -24], [49, 49], [67, 1], 246, 32⟩
  target := ⟨[-12, -15], [25, 30], [67, 1], 246, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_6233_rr_w0_0 ++ lg00AdvLow_0_6233_rr_w0_1 ++ lg00AdvLow_0_6233_rr_w0_2 ++
      lg00AdvLow_0_6233_rr_w0_3 ++ lg00AdvLow_0_6233_rr_w0_4), (lg00AdvLow_0_6233_rr_w1_0 ++
      lg00AdvLow_0_6233_rr_w1_1 ++ lg00AdvLow_0_6233_rr_w1_2 ++ lg00AdvLow_0_6233_rr_w1_3 ++
      lg00AdvLow_0_6233_rr_w1_4)]

noncomputable def lg00AdvLow_0_6234_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 247, 32⟩
  lb := ⟨[-24, -24], [49, 49], [67, 1], 247, 32⟩
  target := ⟨[-12, -16], [25, 32], [67, 1], 247, 32⟩
  scale := 204
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_6234_rr_w0_0 ++ lg00AdvLow_0_6234_rr_w0_1 ++ lg00AdvLow_0_6234_rr_w0_2 ++
      lg00AdvLow_0_6234_rr_w0_3 ++ lg00AdvLow_0_6234_rr_w0_4), (lg00AdvLow_0_6234_rr_w1_0 ++
      lg00AdvLow_0_6234_rr_w1_1 ++ lg00AdvLow_0_6234_rr_w1_2 ++ lg00AdvLow_0_6234_rr_w1_3 ++
      lg00AdvLow_0_6234_rr_w1_4)]

noncomputable def lg00AdvLow_0_6235_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 250, 32⟩
  target := ⟨[-13, -16], [27, 33], [93, 1], 250, 32⟩
  scale := 204
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_6235_ri_w0_0 ++ lg00AdvLow_0_6235_ri_w0_1 ++ lg00AdvLow_0_6235_ri_w0_2 ++
      lg00AdvLow_0_6235_ri_w0_3 ++ lg00AdvLow_0_6235_ri_w0_4 ++ lg00AdvLow_0_6235_ri_w0_5 ++
      lg00AdvLow_0_6235_ri_w0_6), (lg00AdvLow_0_6235_ri_w1_0 ++ lg00AdvLow_0_6235_ri_w1_1 ++
      lg00AdvLow_0_6235_ri_w1_2 ++ lg00AdvLow_0_6235_ri_w1_3 ++ lg00AdvLow_0_6235_ri_w1_4 ++
      lg00AdvLow_0_6235_ri_w1_5 ++ lg00AdvLow_0_6235_ri_w1_6), (lg00AdvLow_0_6235_ri_w2_0 ++
      lg00AdvLow_0_6235_ri_w2_1 ++ lg00AdvLow_0_6235_ri_w2_2 ++ lg00AdvLow_0_6235_ri_w2_3 ++
      lg00AdvLow_0_6235_ri_w2_4 ++ lg00AdvLow_0_6235_ri_w2_5 ++ lg00AdvLow_0_6235_ri_w2_6)]

noncomputable def lg00AdvLow_0_6236_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 251, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 251, 32⟩
  target := ⟨[-13, -17], [27, 35], [93, 1], 251, 32⟩
  scale := 205
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_6236_ri_w0_0 ++ lg00AdvLow_0_6236_ri_w0_1 ++ lg00AdvLow_0_6236_ri_w0_2 ++
      lg00AdvLow_0_6236_ri_w0_3 ++ lg00AdvLow_0_6236_ri_w0_4 ++ lg00AdvLow_0_6236_ri_w0_5 ++
      lg00AdvLow_0_6236_ri_w0_6), (lg00AdvLow_0_6236_ri_w1_0 ++ lg00AdvLow_0_6236_ri_w1_1 ++
      lg00AdvLow_0_6236_ri_w1_2 ++ lg00AdvLow_0_6236_ri_w1_3 ++ lg00AdvLow_0_6236_ri_w1_4 ++
      lg00AdvLow_0_6236_ri_w1_5 ++ lg00AdvLow_0_6236_ri_w1_6), (lg00AdvLow_0_6236_ri_w2_0 ++
      lg00AdvLow_0_6236_ri_w2_1 ++ lg00AdvLow_0_6236_ri_w2_2 ++ lg00AdvLow_0_6236_ri_w2_3 ++
      lg00AdvLow_0_6236_ri_w2_4 ++ lg00AdvLow_0_6236_ri_w2_5 ++ lg00AdvLow_0_6236_ri_w2_6)]

noncomputable def lg00AdvLow_0_6237_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 247, 32⟩
  lb := ⟨[-24, -24], [49, 49], [67, 1], 247, 32⟩
  target := ⟨[-12, -16], [25, 32], [67, 1], 247, 32⟩
  scale := 204
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_6237_rr_w0_0 ++ lg00AdvLow_0_6237_rr_w0_1 ++ lg00AdvLow_0_6237_rr_w0_2 ++
      lg00AdvLow_0_6237_rr_w0_3 ++ lg00AdvLow_0_6237_rr_w0_4), (lg00AdvLow_0_6237_rr_w1_0 ++
      lg00AdvLow_0_6237_rr_w1_1 ++ lg00AdvLow_0_6237_rr_w1_2 ++ lg00AdvLow_0_6237_rr_w1_3 ++
      lg00AdvLow_0_6237_rr_w1_4)]

noncomputable def lg00AdvLow_0_6238_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 249, 32⟩
  lb := ⟨[-24, -24], [49, 49], [67, 1], 249, 32⟩
  target := ⟨[-12, -16], [25, 33], [67, 1], 249, 32⟩
  scale := 204
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_6238_rr_w0_0 ++ lg00AdvLow_0_6238_rr_w0_1 ++ lg00AdvLow_0_6238_rr_w0_2 ++
      lg00AdvLow_0_6238_rr_w0_3 ++ lg00AdvLow_0_6238_rr_w0_4), (lg00AdvLow_0_6238_rr_w1_0 ++
      lg00AdvLow_0_6238_rr_w1_1 ++ lg00AdvLow_0_6238_rr_w1_2 ++ lg00AdvLow_0_6238_rr_w1_3 ++
      lg00AdvLow_0_6238_rr_w1_4)]

noncomputable def lg00AdvLow_0_6239_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 251, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 251, 32⟩
  target := ⟨[-13, -17], [27, 35], [93, 1], 251, 32⟩
  scale := 204
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_6239_ri_w0_0 ++ lg00AdvLow_0_6239_ri_w0_1 ++ lg00AdvLow_0_6239_ri_w0_2 ++
      lg00AdvLow_0_6239_ri_w0_3 ++ lg00AdvLow_0_6239_ri_w0_4 ++ lg00AdvLow_0_6239_ri_w0_5 ++
      lg00AdvLow_0_6239_ri_w0_6), (lg00AdvLow_0_6239_ri_w1_0 ++ lg00AdvLow_0_6239_ri_w1_1 ++
      lg00AdvLow_0_6239_ri_w1_2 ++ lg00AdvLow_0_6239_ri_w1_3 ++ lg00AdvLow_0_6239_ri_w1_4 ++
      lg00AdvLow_0_6239_ri_w1_5 ++ lg00AdvLow_0_6239_ri_w1_6), (lg00AdvLow_0_6239_ri_w2_0 ++
      lg00AdvLow_0_6239_ri_w2_1 ++ lg00AdvLow_0_6239_ri_w2_2 ++ lg00AdvLow_0_6239_ri_w2_3 ++
      lg00AdvLow_0_6239_ri_w2_4 ++ lg00AdvLow_0_6239_ri_w2_5 ++ lg00AdvLow_0_6239_ri_w2_6)]

noncomputable def lg00AdvLow_0_6240_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 252, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 252, 32⟩
  target := ⟨[-13, -18], [27, 37], [93, 1], 252, 32⟩
  scale := 205
  outLog := 196
  rounded :=
    [(lg00AdvLow_0_6240_ri_w0_0 ++ lg00AdvLow_0_6240_ri_w0_1 ++ lg00AdvLow_0_6240_ri_w0_2 ++
      lg00AdvLow_0_6240_ri_w0_3 ++ lg00AdvLow_0_6240_ri_w0_4 ++ lg00AdvLow_0_6240_ri_w0_5 ++
      lg00AdvLow_0_6240_ri_w0_6), (lg00AdvLow_0_6240_ri_w1_0 ++ lg00AdvLow_0_6240_ri_w1_1 ++
      lg00AdvLow_0_6240_ri_w1_2 ++ lg00AdvLow_0_6240_ri_w1_3 ++ lg00AdvLow_0_6240_ri_w1_4 ++
      lg00AdvLow_0_6240_ri_w1_5 ++ lg00AdvLow_0_6240_ri_w1_6), (lg00AdvLow_0_6240_ri_w2_0 ++
      lg00AdvLow_0_6240_ri_w2_1 ++ lg00AdvLow_0_6240_ri_w2_2 ++ lg00AdvLow_0_6240_ri_w2_3 ++
      lg00AdvLow_0_6240_ri_w2_4 ++ lg00AdvLow_0_6240_ri_w2_5 ++ lg00AdvLow_0_6240_ri_w2_6)]

noncomputable def lg00AdvLow_0_6241_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 250, 32⟩
  target := ⟨[-13, -16], [27, 33], [93, 1], 250, 32⟩
  scale := 204
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_6241_ri_w0_0 ++ lg00AdvLow_0_6241_ri_w0_1 ++ lg00AdvLow_0_6241_ri_w0_2 ++
      lg00AdvLow_0_6241_ri_w0_3 ++ lg00AdvLow_0_6241_ri_w0_4 ++ lg00AdvLow_0_6241_ri_w0_5 ++
      lg00AdvLow_0_6241_ri_w0_6), (lg00AdvLow_0_6241_ri_w1_0 ++ lg00AdvLow_0_6241_ri_w1_1 ++
      lg00AdvLow_0_6241_ri_w1_2 ++ lg00AdvLow_0_6241_ri_w1_3 ++ lg00AdvLow_0_6241_ri_w1_4 ++
      lg00AdvLow_0_6241_ri_w1_5 ++ lg00AdvLow_0_6241_ri_w1_6), (lg00AdvLow_0_6241_ri_w2_0 ++
      lg00AdvLow_0_6241_ri_w2_1 ++ lg00AdvLow_0_6241_ri_w2_2 ++ lg00AdvLow_0_6241_ri_w2_3 ++
      lg00AdvLow_0_6241_ri_w2_4 ++ lg00AdvLow_0_6241_ri_w2_5 ++ lg00AdvLow_0_6241_ri_w2_6)]

noncomputable def lg00AdvLow_0_6242_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 251, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 251, 32⟩
  target := ⟨[-13, -17], [27, 35], [93, 1], 251, 32⟩
  scale := 204
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_6242_ri_w0_0 ++ lg00AdvLow_0_6242_ri_w0_1 ++ lg00AdvLow_0_6242_ri_w0_2 ++
      lg00AdvLow_0_6242_ri_w0_3 ++ lg00AdvLow_0_6242_ri_w0_4 ++ lg00AdvLow_0_6242_ri_w0_5 ++
      lg00AdvLow_0_6242_ri_w0_6), (lg00AdvLow_0_6242_ri_w1_0 ++ lg00AdvLow_0_6242_ri_w1_1 ++
      lg00AdvLow_0_6242_ri_w1_2 ++ lg00AdvLow_0_6242_ri_w1_3 ++ lg00AdvLow_0_6242_ri_w1_4 ++
      lg00AdvLow_0_6242_ri_w1_5 ++ lg00AdvLow_0_6242_ri_w1_6), (lg00AdvLow_0_6242_ri_w2_0 ++
      lg00AdvLow_0_6242_ri_w2_1 ++ lg00AdvLow_0_6242_ri_w2_2 ++ lg00AdvLow_0_6242_ri_w2_3 ++
      lg00AdvLow_0_6242_ri_w2_4 ++ lg00AdvLow_0_6242_ri_w2_5 ++ lg00AdvLow_0_6242_ri_w2_6)]

noncomputable def lg00AdvLow_0_6244_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 251, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 251, 32⟩
  target := ⟨[-13, -17], [27, 35], [93, 1], 251, 32⟩
  scale := 205
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_6244_ri_w0_0 ++ lg00AdvLow_0_6244_ri_w0_1 ++ lg00AdvLow_0_6244_ri_w0_2 ++
      lg00AdvLow_0_6244_ri_w0_3 ++ lg00AdvLow_0_6244_ri_w0_4 ++ lg00AdvLow_0_6244_ri_w0_5 ++
      lg00AdvLow_0_6244_ri_w0_6), (lg00AdvLow_0_6244_ri_w1_0 ++ lg00AdvLow_0_6244_ri_w1_1 ++
      lg00AdvLow_0_6244_ri_w1_2 ++ lg00AdvLow_0_6244_ri_w1_3 ++ lg00AdvLow_0_6244_ri_w1_4 ++
      lg00AdvLow_0_6244_ri_w1_5 ++ lg00AdvLow_0_6244_ri_w1_6), (lg00AdvLow_0_6244_ri_w2_0 ++
      lg00AdvLow_0_6244_ri_w2_1 ++ lg00AdvLow_0_6244_ri_w2_2 ++ lg00AdvLow_0_6244_ri_w2_3 ++
      lg00AdvLow_0_6244_ri_w2_4 ++ lg00AdvLow_0_6244_ri_w2_5 ++ lg00AdvLow_0_6244_ri_w2_6)]

noncomputable def lg00AdvLow_0_6245_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 252, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 252, 32⟩
  target := ⟨[-13, -18], [27, 37], [93, 1], 252, 32⟩
  scale := 205
  outLog := 196
  rounded :=
    [(lg00AdvLow_0_6245_ri_w0_0 ++ lg00AdvLow_0_6245_ri_w0_1 ++ lg00AdvLow_0_6245_ri_w0_2 ++
      lg00AdvLow_0_6245_ri_w0_3 ++ lg00AdvLow_0_6245_ri_w0_4 ++ lg00AdvLow_0_6245_ri_w0_5 ++
      lg00AdvLow_0_6245_ri_w0_6), (lg00AdvLow_0_6245_ri_w1_0 ++ lg00AdvLow_0_6245_ri_w1_1 ++
      lg00AdvLow_0_6245_ri_w1_2 ++ lg00AdvLow_0_6245_ri_w1_3 ++ lg00AdvLow_0_6245_ri_w1_4 ++
      lg00AdvLow_0_6245_ri_w1_5 ++ lg00AdvLow_0_6245_ri_w1_6), (lg00AdvLow_0_6245_ri_w2_0 ++
      lg00AdvLow_0_6245_ri_w2_1 ++ lg00AdvLow_0_6245_ri_w2_2 ++ lg00AdvLow_0_6245_ri_w2_3 ++
      lg00AdvLow_0_6245_ri_w2_4 ++ lg00AdvLow_0_6245_ri_w2_5 ++ lg00AdvLow_0_6245_ri_w2_6)]

noncomputable def lg00AdvLow_0_6350_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [89, 1], 252, 32⟩
  lb := ⟨[-17, -22], [35, 45], [89, 1], 252, 32⟩
  target := ⟨[-9, -10], [19, 21], [89, 1], 252, 32⟩
  scale := 206
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_6350_rr_w0_0 ++ lg00AdvLow_0_6350_rr_w0_1 ++ lg00AdvLow_0_6350_rr_w0_2 ++
      lg00AdvLow_0_6350_rr_w0_3 ++ lg00AdvLow_0_6350_rr_w0_4 ++ lg00AdvLow_0_6350_rr_w0_5 ++
      lg00AdvLow_0_6350_rr_w0_6), (lg00AdvLow_0_6350_rr_w1_0 ++ lg00AdvLow_0_6350_rr_w1_1 ++
      lg00AdvLow_0_6350_rr_w1_2 ++ lg00AdvLow_0_6350_rr_w1_3 ++ lg00AdvLow_0_6350_rr_w1_4 ++
      lg00AdvLow_0_6350_rr_w1_5 ++ lg00AdvLow_0_6350_rr_w1_6), (lg00AdvLow_0_6350_rr_w2_0 ++
      lg00AdvLow_0_6350_rr_w2_1 ++ lg00AdvLow_0_6350_rr_w2_2 ++ lg00AdvLow_0_6350_rr_w2_3 ++
      lg00AdvLow_0_6350_rr_w2_4 ++ lg00AdvLow_0_6350_rr_w2_5 ++ lg00AdvLow_0_6350_rr_w2_6)]

noncomputable def lg00AdvLow_1_21_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 266, 32⟩
  lb := ⟨[-22, -29], [46, 58], [108, 1], 266, 32⟩
  target := ⟨[-16, -21], [34, 43], [108, 1], 266, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_21_0_ir_w0_0 ++ lg00AdvLow_1_21_0_ir_w0_1 ++ lg00AdvLow_1_21_0_ir_w0_2 ++
      lg00AdvLow_1_21_0_ir_w0_3 ++ lg00AdvLow_1_21_0_ir_w0_4 ++ lg00AdvLow_1_21_0_ir_w0_5 ++
      lg00AdvLow_1_21_0_ir_w0_6 ++ lg00AdvLow_1_21_0_ir_w0_7), (lg00AdvLow_1_21_0_ir_w1_0 ++
      lg00AdvLow_1_21_0_ir_w1_1 ++ lg00AdvLow_1_21_0_ir_w1_2 ++ lg00AdvLow_1_21_0_ir_w1_3 ++
      lg00AdvLow_1_21_0_ir_w1_4 ++ lg00AdvLow_1_21_0_ir_w1_5 ++ lg00AdvLow_1_21_0_ir_w1_6 ++
      lg00AdvLow_1_21_0_ir_w1_7), (lg00AdvLow_1_21_0_ir_w2_0 ++ lg00AdvLow_1_21_0_ir_w2_1 ++
      lg00AdvLow_1_21_0_ir_w2_2 ++ lg00AdvLow_1_21_0_ir_w2_3 ++ lg00AdvLow_1_21_0_ir_w2_4 ++
      lg00AdvLow_1_21_0_ir_w2_5 ++ lg00AdvLow_1_21_0_ir_w2_6 ++ lg00AdvLow_1_21_0_ir_w2_7)]

noncomputable def lg00AdvLow_1_21_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 265, 32⟩
  lb := ⟨[-22, -29], [46, 58], [108, 1], 265, 32⟩
  target := ⟨[-16, -21], [34, 43], [108, 1], 265, 32⟩
  scale := 203
  outLog := 198
  rounded :=
    [(lg00AdvLow_1_21_1_ir_w0_0 ++ lg00AdvLow_1_21_1_ir_w0_1 ++ lg00AdvLow_1_21_1_ir_w0_2 ++
      lg00AdvLow_1_21_1_ir_w0_3 ++ lg00AdvLow_1_21_1_ir_w0_4 ++ lg00AdvLow_1_21_1_ir_w0_5 ++
      lg00AdvLow_1_21_1_ir_w0_6 ++ lg00AdvLow_1_21_1_ir_w0_7), (lg00AdvLow_1_21_1_ir_w1_0 ++
      lg00AdvLow_1_21_1_ir_w1_1 ++ lg00AdvLow_1_21_1_ir_w1_2 ++ lg00AdvLow_1_21_1_ir_w1_3 ++
      lg00AdvLow_1_21_1_ir_w1_4 ++ lg00AdvLow_1_21_1_ir_w1_5 ++ lg00AdvLow_1_21_1_ir_w1_6 ++
      lg00AdvLow_1_21_1_ir_w1_7), (lg00AdvLow_1_21_1_ir_w2_0 ++ lg00AdvLow_1_21_1_ir_w2_1 ++
      lg00AdvLow_1_21_1_ir_w2_2 ++ lg00AdvLow_1_21_1_ir_w2_3 ++ lg00AdvLow_1_21_1_ir_w2_4 ++
      lg00AdvLow_1_21_1_ir_w2_5 ++ lg00AdvLow_1_21_1_ir_w2_6 ++ lg00AdvLow_1_21_1_ir_w2_7)]

noncomputable def lg00AdvLow_1_22_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [109, 1], 268, 32⟩
  lb := ⟨[-24, -28], [47, 59], [109, 1], 268, 32⟩
  target := ⟨[-18, -20], [36, 43], [109, 1], 268, 32⟩
  scale := 203
  outLog := 198
  rounded :=
    [(lg00AdvLow_1_22_0_ir_w0_0 ++ lg00AdvLow_1_22_0_ir_w0_1 ++ lg00AdvLow_1_22_0_ir_w0_2 ++
      lg00AdvLow_1_22_0_ir_w0_3 ++ lg00AdvLow_1_22_0_ir_w0_4 ++ lg00AdvLow_1_22_0_ir_w0_5 ++
      lg00AdvLow_1_22_0_ir_w0_6 ++ lg00AdvLow_1_22_0_ir_w0_7), (lg00AdvLow_1_22_0_ir_w1_0 ++
      lg00AdvLow_1_22_0_ir_w1_1 ++ lg00AdvLow_1_22_0_ir_w1_2 ++ lg00AdvLow_1_22_0_ir_w1_3 ++
      lg00AdvLow_1_22_0_ir_w1_4 ++ lg00AdvLow_1_22_0_ir_w1_5 ++ lg00AdvLow_1_22_0_ir_w1_6 ++
      lg00AdvLow_1_22_0_ir_w1_7), (lg00AdvLow_1_22_0_ir_w2_0 ++ lg00AdvLow_1_22_0_ir_w2_1 ++
      lg00AdvLow_1_22_0_ir_w2_2 ++ lg00AdvLow_1_22_0_ir_w2_3 ++ lg00AdvLow_1_22_0_ir_w2_4 ++
      lg00AdvLow_1_22_0_ir_w2_5 ++ lg00AdvLow_1_22_0_ir_w2_6 ++ lg00AdvLow_1_22_0_ir_w2_7)]

noncomputable def lg00AdvLow_1_22_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [109, 1], 268, 32⟩
  lb := ⟨[-24, -28], [47, 59], [109, 1], 268, 32⟩
  target := ⟨[-18, -20], [35, 44], [109, 1], 268, 32⟩
  scale := 203
  outLog := 198
  rounded :=
    [(lg00AdvLow_1_22_1_ir_w0_0 ++ lg00AdvLow_1_22_1_ir_w0_1 ++ lg00AdvLow_1_22_1_ir_w0_2 ++
      lg00AdvLow_1_22_1_ir_w0_3 ++ lg00AdvLow_1_22_1_ir_w0_4 ++ lg00AdvLow_1_22_1_ir_w0_5 ++
      lg00AdvLow_1_22_1_ir_w0_6 ++ lg00AdvLow_1_22_1_ir_w0_7), (lg00AdvLow_1_22_1_ir_w1_0 ++
      lg00AdvLow_1_22_1_ir_w1_1 ++ lg00AdvLow_1_22_1_ir_w1_2 ++ lg00AdvLow_1_22_1_ir_w1_3 ++
      lg00AdvLow_1_22_1_ir_w1_4 ++ lg00AdvLow_1_22_1_ir_w1_5 ++ lg00AdvLow_1_22_1_ir_w1_6 ++
      lg00AdvLow_1_22_1_ir_w1_7), (lg00AdvLow_1_22_1_ir_w2_0 ++ lg00AdvLow_1_22_1_ir_w2_1 ++
      lg00AdvLow_1_22_1_ir_w2_2 ++ lg00AdvLow_1_22_1_ir_w2_3 ++ lg00AdvLow_1_22_1_ir_w2_4 ++
      lg00AdvLow_1_22_1_ir_w2_5 ++ lg00AdvLow_1_22_1_ir_w2_6 ++ lg00AdvLow_1_22_1_ir_w2_7)]

noncomputable def lg00AdvLow_0_7158_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [65, 1], 243, 32⟩
  lb := ⟨[-24, -24], [49, 49], [65, 1], 243, 32⟩
  target := ⟨[-10, -10], [21, 21], [65, 1], 243, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_7158_rr_w0_0 ++ lg00AdvLow_0_7158_rr_w0_1 ++ lg00AdvLow_0_7158_rr_w0_2 ++
      lg00AdvLow_0_7158_rr_w0_3 ++ lg00AdvLow_0_7158_rr_w0_4), (lg00AdvLow_0_7158_rr_w1_0 ++
      lg00AdvLow_0_7158_rr_w1_1 ++ lg00AdvLow_0_7158_rr_w1_2 ++ lg00AdvLow_0_7158_rr_w1_3 ++
      lg00AdvLow_0_7158_rr_w1_4)]

noncomputable def lg00AdvLow_0_7159_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [65, 1], 243, 32⟩
  lb := ⟨[-24, -24], [49, 49], [65, 1], 243, 32⟩
  target := ⟨[-10, -11], [21, 23], [65, 1], 243, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_7159_ri_w0_0 ++ lg00AdvLow_0_7159_ri_w0_1 ++ lg00AdvLow_0_7159_ri_w0_2 ++
      lg00AdvLow_0_7159_ri_w0_3 ++ lg00AdvLow_0_7159_ri_w0_4), (lg00AdvLow_0_7159_ri_w1_0 ++
      lg00AdvLow_0_7159_ri_w1_1 ++ lg00AdvLow_0_7159_ri_w1_2 ++ lg00AdvLow_0_7159_ri_w1_3 ++
      lg00AdvLow_0_7159_ri_w1_4)]

noncomputable def lg00AdvLow_0_7160_ri : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [65, 1], 243, 32⟩
  lb := ⟨[-24, -24], [49, 49], [65, 1], 243, 32⟩
  target := ⟨[-10, -10], [21, 21], [65, 1], 243, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_7160_ri_w0_0 ++ lg00AdvLow_0_7160_ri_w0_1 ++ lg00AdvLow_0_7160_ri_w0_2 ++
      lg00AdvLow_0_7160_ri_w0_3 ++ lg00AdvLow_0_7160_ri_w0_4), (lg00AdvLow_0_7160_ri_w1_0 ++
      lg00AdvLow_0_7160_ri_w1_1 ++ lg00AdvLow_0_7160_ri_w1_2 ++ lg00AdvLow_0_7160_ri_w1_3 ++
      lg00AdvLow_0_7160_ri_w1_4)]

noncomputable def lg00AdvLow_0_7161_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 248, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 248, 32⟩
  target := ⟨[-11, -12], [23, 25], [93, 1], 248, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_7161_rr_w0_0 ++ lg00AdvLow_0_7161_rr_w0_1 ++ lg00AdvLow_0_7161_rr_w0_2 ++
      lg00AdvLow_0_7161_rr_w0_3 ++ lg00AdvLow_0_7161_rr_w0_4 ++ lg00AdvLow_0_7161_rr_w0_5 ++
      lg00AdvLow_0_7161_rr_w0_6), (lg00AdvLow_0_7161_rr_w1_0 ++ lg00AdvLow_0_7161_rr_w1_1 ++
      lg00AdvLow_0_7161_rr_w1_2 ++ lg00AdvLow_0_7161_rr_w1_3 ++ lg00AdvLow_0_7161_rr_w1_4 ++
      lg00AdvLow_0_7161_rr_w1_5 ++ lg00AdvLow_0_7161_rr_w1_6), (lg00AdvLow_0_7161_rr_w2_0 ++
      lg00AdvLow_0_7161_rr_w2_1 ++ lg00AdvLow_0_7161_rr_w2_2 ++ lg00AdvLow_0_7161_rr_w2_3 ++
      lg00AdvLow_0_7161_rr_w2_4 ++ lg00AdvLow_0_7161_rr_w2_5 ++ lg00AdvLow_0_7161_rr_w2_6)]

noncomputable def lg00AdvLow_0_7162_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [65, 1], 243, 32⟩
  lb := ⟨[-24, -24], [49, 49], [65, 1], 243, 32⟩
  target := ⟨[-11, -11], [23, 23], [65, 1], 243, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_7162_rr_w0_0 ++ lg00AdvLow_0_7162_rr_w0_1 ++ lg00AdvLow_0_7162_rr_w0_2 ++
      lg00AdvLow_0_7162_rr_w0_3 ++ lg00AdvLow_0_7162_rr_w0_4), (lg00AdvLow_0_7162_rr_w1_0 ++
      lg00AdvLow_0_7162_rr_w1_1 ++ lg00AdvLow_0_7162_rr_w1_2 ++ lg00AdvLow_0_7162_rr_w1_3 ++
      lg00AdvLow_0_7162_rr_w1_4)]

noncomputable def lg00AdvLow_0_7163_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [65, 1], 243, 32⟩
  lb := ⟨[-24, -24], [49, 49], [65, 1], 243, 32⟩
  target := ⟨[-10, -11], [21, 23], [65, 1], 243, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_7163_rr_w0_0 ++ lg00AdvLow_0_7163_rr_w0_1 ++ lg00AdvLow_0_7163_rr_w0_2 ++
      lg00AdvLow_0_7163_rr_w0_3 ++ lg00AdvLow_0_7163_rr_w0_4), (lg00AdvLow_0_7163_rr_w1_0 ++
      lg00AdvLow_0_7163_rr_w1_1 ++ lg00AdvLow_0_7163_rr_w1_2 ++ lg00AdvLow_0_7163_rr_w1_3 ++
      lg00AdvLow_0_7163_rr_w1_4)]

noncomputable def lg00AdvLow_0_7164_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 248, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 248, 32⟩
  target := ⟨[-12, -13], [25, 27], [93, 1], 248, 32⟩
  scale := 205
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_7164_ri_w0_0 ++ lg00AdvLow_0_7164_ri_w0_1 ++ lg00AdvLow_0_7164_ri_w0_2 ++
      lg00AdvLow_0_7164_ri_w0_3 ++ lg00AdvLow_0_7164_ri_w0_4 ++ lg00AdvLow_0_7164_ri_w0_5 ++
      lg00AdvLow_0_7164_ri_w0_6), (lg00AdvLow_0_7164_ri_w1_0 ++ lg00AdvLow_0_7164_ri_w1_1 ++
      lg00AdvLow_0_7164_ri_w1_2 ++ lg00AdvLow_0_7164_ri_w1_3 ++ lg00AdvLow_0_7164_ri_w1_4 ++
      lg00AdvLow_0_7164_ri_w1_5 ++ lg00AdvLow_0_7164_ri_w1_6), (lg00AdvLow_0_7164_ri_w2_0 ++
      lg00AdvLow_0_7164_ri_w2_1 ++ lg00AdvLow_0_7164_ri_w2_2 ++ lg00AdvLow_0_7164_ri_w2_3 ++
      lg00AdvLow_0_7164_ri_w2_4 ++ lg00AdvLow_0_7164_ri_w2_5 ++ lg00AdvLow_0_7164_ri_w2_6)]

noncomputable def lg00AdvLow_0_7165_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [65, 1], 243, 32⟩
  lb := ⟨[-24, -24], [49, 49], [65, 1], 243, 32⟩
  target := ⟨[-10, -11], [21, 23], [65, 1], 243, 32⟩
  scale := 205
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_7165_rr_w0_0 ++ lg00AdvLow_0_7165_rr_w0_1 ++ lg00AdvLow_0_7165_rr_w0_2 ++
      lg00AdvLow_0_7165_rr_w0_3 ++ lg00AdvLow_0_7165_rr_w0_4), (lg00AdvLow_0_7165_rr_w1_0 ++
      lg00AdvLow_0_7165_rr_w1_1 ++ lg00AdvLow_0_7165_rr_w1_2 ++ lg00AdvLow_0_7165_rr_w1_3 ++
      lg00AdvLow_0_7165_rr_w1_4)]

noncomputable def lg00AdvLow_0_7166_rr : PackedAdvice where
  la := ⟨[-7, -8], [15, 17], [65, 1], 243, 32⟩
  lb := ⟨[-24, -24], [49, 49], [65, 1], 243, 32⟩
  target := ⟨[-10, -10], [21, 21], [65, 1], 243, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_7166_rr_w0_0 ++ lg00AdvLow_0_7166_rr_w0_1 ++ lg00AdvLow_0_7166_rr_w0_2 ++
      lg00AdvLow_0_7166_rr_w0_3 ++ lg00AdvLow_0_7166_rr_w0_4), (lg00AdvLow_0_7166_rr_w1_0 ++
      lg00AdvLow_0_7166_rr_w1_1 ++ lg00AdvLow_0_7166_rr_w1_2 ++ lg00AdvLow_0_7166_rr_w1_3 ++
      lg00AdvLow_0_7166_rr_w1_4)]

noncomputable def lg00AdvLow_0_7167_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 248, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 248, 32⟩
  target := ⟨[-11, -12], [23, 25], [93, 1], 248, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_7167_ri_w0_0 ++ lg00AdvLow_0_7167_ri_w0_1 ++ lg00AdvLow_0_7167_ri_w0_2 ++
      lg00AdvLow_0_7167_ri_w0_3 ++ lg00AdvLow_0_7167_ri_w0_4 ++ lg00AdvLow_0_7167_ri_w0_5 ++
      lg00AdvLow_0_7167_ri_w0_6), (lg00AdvLow_0_7167_ri_w1_0 ++ lg00AdvLow_0_7167_ri_w1_1 ++
      lg00AdvLow_0_7167_ri_w1_2 ++ lg00AdvLow_0_7167_ri_w1_3 ++ lg00AdvLow_0_7167_ri_w1_4 ++
      lg00AdvLow_0_7167_ri_w1_5 ++ lg00AdvLow_0_7167_ri_w1_6), (lg00AdvLow_0_7167_ri_w2_0 ++
      lg00AdvLow_0_7167_ri_w2_1 ++ lg00AdvLow_0_7167_ri_w2_2 ++ lg00AdvLow_0_7167_ri_w2_3 ++
      lg00AdvLow_0_7167_ri_w2_4 ++ lg00AdvLow_0_7167_ri_w2_5 ++ lg00AdvLow_0_7167_ri_w2_6)]

noncomputable def lg00AdvLow_0_7168_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 248, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 248, 32⟩
  target := ⟨[-12, -13], [25, 27], [93, 1], 248, 32⟩
  scale := 205
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_7168_ri_w0_0 ++ lg00AdvLow_0_7168_ri_w0_1 ++ lg00AdvLow_0_7168_ri_w0_2 ++
      lg00AdvLow_0_7168_ri_w0_3 ++ lg00AdvLow_0_7168_ri_w0_4 ++ lg00AdvLow_0_7168_ri_w0_5 ++
      lg00AdvLow_0_7168_ri_w0_6), (lg00AdvLow_0_7168_ri_w1_0 ++ lg00AdvLow_0_7168_ri_w1_1 ++
      lg00AdvLow_0_7168_ri_w1_2 ++ lg00AdvLow_0_7168_ri_w1_3 ++ lg00AdvLow_0_7168_ri_w1_4 ++
      lg00AdvLow_0_7168_ri_w1_5 ++ lg00AdvLow_0_7168_ri_w1_6), (lg00AdvLow_0_7168_ri_w2_0 ++
      lg00AdvLow_0_7168_ri_w2_1 ++ lg00AdvLow_0_7168_ri_w2_2 ++ lg00AdvLow_0_7168_ri_w2_3 ++
      lg00AdvLow_0_7168_ri_w2_4 ++ lg00AdvLow_0_7168_ri_w2_5 ++ lg00AdvLow_0_7168_ri_w2_6)]

noncomputable def lg00AdvLow_0_7169_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 248, 32⟩
  lb := ⟨[-24, -24], [49, 49], [93, 1], 248, 32⟩
  target := ⟨[-11, -12], [23, 25], [93, 1], 248, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_7169_ri_w0_0 ++ lg00AdvLow_0_7169_ri_w0_1 ++ lg00AdvLow_0_7169_ri_w0_2 ++
      lg00AdvLow_0_7169_ri_w0_3 ++ lg00AdvLow_0_7169_ri_w0_4 ++ lg00AdvLow_0_7169_ri_w0_5 ++
      lg00AdvLow_0_7169_ri_w0_6), (lg00AdvLow_0_7169_ri_w1_0 ++ lg00AdvLow_0_7169_ri_w1_1 ++
      lg00AdvLow_0_7169_ri_w1_2 ++ lg00AdvLow_0_7169_ri_w1_3 ++ lg00AdvLow_0_7169_ri_w1_4 ++
      lg00AdvLow_0_7169_ri_w1_5 ++ lg00AdvLow_0_7169_ri_w1_6), (lg00AdvLow_0_7169_ri_w2_0 ++
      lg00AdvLow_0_7169_ri_w2_1 ++ lg00AdvLow_0_7169_ri_w2_2 ++ lg00AdvLow_0_7169_ri_w2_3 ++
      lg00AdvLow_0_7169_ri_w2_4 ++ lg00AdvLow_0_7169_ri_w2_5 ++ lg00AdvLow_0_7169_ri_w2_6)]

noncomputable def lg00AdvLow_0_7230_ri : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [83, 1], 240, 32⟩
  lb := ⟨[-21, -24], [42, 49], [83, 1], 240, 32⟩
  target := ⟨[-8, -9], [17, 19], [83, 1], 240, 32⟩
  scale := 207
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_7230_ri_w0_0 ++ lg00AdvLow_0_7230_ri_w0_1 ++ lg00AdvLow_0_7230_ri_w0_2 ++
      lg00AdvLow_0_7230_ri_w0_3 ++ lg00AdvLow_0_7230_ri_w0_4 ++ lg00AdvLow_0_7230_ri_w0_5),
      (lg00AdvLow_0_7230_ri_w1_0 ++ lg00AdvLow_0_7230_ri_w1_1 ++ lg00AdvLow_0_7230_ri_w1_2 ++
      lg00AdvLow_0_7230_ri_w1_3 ++ lg00AdvLow_0_7230_ri_w1_4 ++ lg00AdvLow_0_7230_ri_w1_5)]

noncomputable def lg00AdvLow_0_7231_ri : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [82, 1], 240, 32⟩
  lb := ⟨[-21, -23], [42, 48], [82, 1], 240, 32⟩
  target := ⟨[-8, -10], [17, 21], [82, 1], 240, 32⟩
  scale := 206
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7231_ri_w0_0 ++ lg00AdvLow_0_7231_ri_w0_1 ++ lg00AdvLow_0_7231_ri_w0_2 ++
      lg00AdvLow_0_7231_ri_w0_3 ++ lg00AdvLow_0_7231_ri_w0_4 ++ lg00AdvLow_0_7231_ri_w0_5),
      (lg00AdvLow_0_7231_ri_w1_0 ++ lg00AdvLow_0_7231_ri_w1_1 ++ lg00AdvLow_0_7231_ri_w1_2 ++
      lg00AdvLow_0_7231_ri_w1_3 ++ lg00AdvLow_0_7231_ri_w1_4 ++ lg00AdvLow_0_7231_ri_w1_5)]

noncomputable def lg00AdvLow_0_7232_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [83, 1], 241, 32⟩
  lb := ⟨[-20, -24], [41, 49], [83, 1], 241, 32⟩
  target := ⟨[-8, -9], [17, 19], [83, 1], 241, 32⟩
  scale := 207
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_7232_rr_w0_0 ++ lg00AdvLow_0_7232_rr_w0_1 ++ lg00AdvLow_0_7232_rr_w0_2 ++
      lg00AdvLow_0_7232_rr_w0_3 ++ lg00AdvLow_0_7232_rr_w0_4 ++ lg00AdvLow_0_7232_rr_w0_5),
      (lg00AdvLow_0_7232_rr_w1_0 ++ lg00AdvLow_0_7232_rr_w1_1 ++ lg00AdvLow_0_7232_rr_w1_2 ++
      lg00AdvLow_0_7232_rr_w1_3 ++ lg00AdvLow_0_7232_rr_w1_4 ++ lg00AdvLow_0_7232_rr_w1_5)]

noncomputable def lg00AdvLow_0_7233_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [83, 1], 240, 32⟩
  lb := ⟨[-24, -24], [49, 49], [83, 1], 240, 32⟩
  target := ⟨[-8, -10], [17, 21], [83, 1], 240, 32⟩
  scale := 206
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7233_rr_w0_0 ++ lg00AdvLow_0_7233_rr_w0_1 ++ lg00AdvLow_0_7233_rr_w0_2 ++
      lg00AdvLow_0_7233_rr_w0_3 ++ lg00AdvLow_0_7233_rr_w0_4 ++ lg00AdvLow_0_7233_rr_w0_5),
      (lg00AdvLow_0_7233_rr_w1_0 ++ lg00AdvLow_0_7233_rr_w1_1 ++ lg00AdvLow_0_7233_rr_w1_2 ++
      lg00AdvLow_0_7233_rr_w1_3 ++ lg00AdvLow_0_7233_rr_w1_4 ++ lg00AdvLow_0_7233_rr_w1_5)]

noncomputable def lg00AdvLow_0_7235_rr : PackedAdvice where
  la := ⟨[-14, -19], [29, 39], [87, 1], 242, 32⟩
  lb := ⟨[-20, -24], [41, 49], [87, 1], 242, 32⟩
  target := ⟨[-9, -11], [19, 23], [87, 1], 242, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_7235_rr_w0_0 ++ lg00AdvLow_0_7235_rr_w0_1 ++ lg00AdvLow_0_7235_rr_w0_2 ++
      lg00AdvLow_0_7235_rr_w0_3 ++ lg00AdvLow_0_7235_rr_w0_4 ++ lg00AdvLow_0_7235_rr_w0_5 ++
      lg00AdvLow_0_7235_rr_w0_6), (lg00AdvLow_0_7235_rr_w1_0 ++ lg00AdvLow_0_7235_rr_w1_1 ++
      lg00AdvLow_0_7235_rr_w1_2 ++ lg00AdvLow_0_7235_rr_w1_3 ++ lg00AdvLow_0_7235_rr_w1_4 ++
      lg00AdvLow_0_7235_rr_w1_5 ++ lg00AdvLow_0_7235_rr_w1_6)]

noncomputable def lg00AdvLow_0_7236_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [83, 1], 244, 32⟩
  lb := ⟨[-22, -24], [45, 49], [83, 1], 244, 32⟩
  target := ⟨[-9, -12], [20, 25], [83, 1], 244, 32⟩
  scale := 205
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7236_rr_w0_0 ++ lg00AdvLow_0_7236_rr_w0_1 ++ lg00AdvLow_0_7236_rr_w0_2 ++
      lg00AdvLow_0_7236_rr_w0_3 ++ lg00AdvLow_0_7236_rr_w0_4 ++ lg00AdvLow_0_7236_rr_w0_5),
      (lg00AdvLow_0_7236_rr_w1_0 ++ lg00AdvLow_0_7236_rr_w1_1 ++ lg00AdvLow_0_7236_rr_w1_2 ++
      lg00AdvLow_0_7236_rr_w1_3 ++ lg00AdvLow_0_7236_rr_w1_4 ++ lg00AdvLow_0_7236_rr_w1_5)]

noncomputable def lg00AdvLow_0_7238_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [81, 1], 240, 32⟩
  lb := ⟨[-21, -23], [43, 47], [81, 1], 240, 32⟩
  target := ⟨[-9, -9], [19, 19], [81, 1], 240, 32⟩
  scale := 206
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_7238_rr_w0_0 ++ lg00AdvLow_0_7238_rr_w0_1 ++ lg00AdvLow_0_7238_rr_w0_2 ++
      lg00AdvLow_0_7238_rr_w0_3 ++ lg00AdvLow_0_7238_rr_w0_4 ++ lg00AdvLow_0_7238_rr_w0_5),
      (lg00AdvLow_0_7238_rr_w1_0 ++ lg00AdvLow_0_7238_rr_w1_1 ++ lg00AdvLow_0_7238_rr_w1_2 ++
      lg00AdvLow_0_7238_rr_w1_3 ++ lg00AdvLow_0_7238_rr_w1_4 ++ lg00AdvLow_0_7238_rr_w1_5)]

noncomputable def lg00AdvLow_0_7239_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [83, 1], 240, 32⟩
  lb := ⟨[-21, -24], [43, 49], [83, 1], 240, 32⟩
  target := ⟨[-8, -10], [17, 21], [83, 1], 240, 32⟩
  scale := 206
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7239_rr_w0_0 ++ lg00AdvLow_0_7239_rr_w0_1 ++ lg00AdvLow_0_7239_rr_w0_2 ++
      lg00AdvLow_0_7239_rr_w0_3 ++ lg00AdvLow_0_7239_rr_w0_4 ++ lg00AdvLow_0_7239_rr_w0_5),
      (lg00AdvLow_0_7239_rr_w1_0 ++ lg00AdvLow_0_7239_rr_w1_1 ++ lg00AdvLow_0_7239_rr_w1_2 ++
      lg00AdvLow_0_7239_rr_w1_3 ++ lg00AdvLow_0_7239_rr_w1_4 ++ lg00AdvLow_0_7239_rr_w1_5)]

noncomputable def lg00AdvLow_0_7240_ri : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [83, 1], 241, 32⟩
  lb := ⟨[-21, -24], [42, 49], [83, 1], 241, 32⟩
  target := ⟨[-8, -9], [17, 19], [83, 1], 241, 32⟩
  scale := 206
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7240_ri_w0_0 ++ lg00AdvLow_0_7240_ri_w0_1 ++ lg00AdvLow_0_7240_ri_w0_2 ++
      lg00AdvLow_0_7240_ri_w0_3 ++ lg00AdvLow_0_7240_ri_w0_4 ++ lg00AdvLow_0_7240_ri_w0_5),
      (lg00AdvLow_0_7240_ri_w1_0 ++ lg00AdvLow_0_7240_ri_w1_1 ++ lg00AdvLow_0_7240_ri_w1_2 ++
      lg00AdvLow_0_7240_ri_w1_3 ++ lg00AdvLow_0_7240_ri_w1_4 ++ lg00AdvLow_0_7240_ri_w1_5)]

noncomputable def lg00AdvLow_0_7241_ri : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [83, 1], 240, 32⟩
  lb := ⟨[-24, -24], [49, 49], [83, 1], 240, 32⟩
  target := ⟨[-8, -10], [18, 21], [83, 1], 240, 32⟩
  scale := 206
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7241_ri_w0_0 ++ lg00AdvLow_0_7241_ri_w0_1 ++ lg00AdvLow_0_7241_ri_w0_2 ++
      lg00AdvLow_0_7241_ri_w0_3 ++ lg00AdvLow_0_7241_ri_w0_4 ++ lg00AdvLow_0_7241_ri_w0_5),
      (lg00AdvLow_0_7241_ri_w1_0 ++ lg00AdvLow_0_7241_ri_w1_1 ++ lg00AdvLow_0_7241_ri_w1_2 ++
      lg00AdvLow_0_7241_ri_w1_3 ++ lg00AdvLow_0_7241_ri_w1_4 ++ lg00AdvLow_0_7241_ri_w1_5)]

noncomputable def lg00AdvLow_0_7243_ri : PackedAdvice where
  la := ⟨[-14, -19], [29, 39], [87, 1], 242, 32⟩
  lb := ⟨[-21, -24], [42, 49], [87, 1], 242, 32⟩
  target := ⟨[-10, -11], [21, 23], [87, 1], 242, 32⟩
  scale := 205
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7243_ri_w0_0 ++ lg00AdvLow_0_7243_ri_w0_1 ++ lg00AdvLow_0_7243_ri_w0_2 ++
      lg00AdvLow_0_7243_ri_w0_3 ++ lg00AdvLow_0_7243_ri_w0_4 ++ lg00AdvLow_0_7243_ri_w0_5 ++
      lg00AdvLow_0_7243_ri_w0_6), (lg00AdvLow_0_7243_ri_w1_0 ++ lg00AdvLow_0_7243_ri_w1_1 ++
      lg00AdvLow_0_7243_ri_w1_2 ++ lg00AdvLow_0_7243_ri_w1_3 ++ lg00AdvLow_0_7243_ri_w1_4 ++
      lg00AdvLow_0_7243_ri_w1_5 ++ lg00AdvLow_0_7243_ri_w1_6)]

noncomputable def lg00AdvLow_0_7244_ri : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [83, 1], 244, 32⟩
  lb := ⟨[-22, -24], [45, 49], [83, 1], 244, 32⟩
  target := ⟨[-10, -12], [21, 25], [83, 1], 244, 32⟩
  scale := 205
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7244_ri_w0_0 ++ lg00AdvLow_0_7244_ri_w0_1 ++ lg00AdvLow_0_7244_ri_w0_2 ++
      lg00AdvLow_0_7244_ri_w0_3 ++ lg00AdvLow_0_7244_ri_w0_4 ++ lg00AdvLow_0_7244_ri_w0_5),
      (lg00AdvLow_0_7244_ri_w1_0 ++ lg00AdvLow_0_7244_ri_w1_1 ++ lg00AdvLow_0_7244_ri_w1_2 ++
      lg00AdvLow_0_7244_ri_w1_3 ++ lg00AdvLow_0_7244_ri_w1_4 ++ lg00AdvLow_0_7244_ri_w1_5)]

noncomputable def lg00AdvLow_0_7246_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [83, 1], 240, 32⟩
  lb := ⟨[-21, -24], [43, 49], [83, 1], 240, 32⟩
  target := ⟨[-8, -10], [17, 21], [83, 1], 240, 32⟩
  scale := 206
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7246_rr_w0_0 ++ lg00AdvLow_0_7246_rr_w0_1 ++ lg00AdvLow_0_7246_rr_w0_2 ++
      lg00AdvLow_0_7246_rr_w0_3 ++ lg00AdvLow_0_7246_rr_w0_4 ++ lg00AdvLow_0_7246_rr_w0_5),
      (lg00AdvLow_0_7246_rr_w1_0 ++ lg00AdvLow_0_7246_rr_w1_1 ++ lg00AdvLow_0_7246_rr_w1_2 ++
      lg00AdvLow_0_7246_rr_w1_3 ++ lg00AdvLow_0_7246_rr_w1_4 ++ lg00AdvLow_0_7246_rr_w1_5)]

noncomputable def lg00AdvLow_0_7247_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [81, 1], 240, 32⟩
  lb := ⟨[-21, -23], [43, 47], [81, 1], 240, 32⟩
  target := ⟨[-8, -11], [17, 23], [81, 1], 240, 32⟩
  scale := 206
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7247_rr_w0_0 ++ lg00AdvLow_0_7247_rr_w0_1 ++ lg00AdvLow_0_7247_rr_w0_2 ++
      lg00AdvLow_0_7247_rr_w0_3 ++ lg00AdvLow_0_7247_rr_w0_4 ++ lg00AdvLow_0_7247_rr_w0_5),
      (lg00AdvLow_0_7247_rr_w1_0 ++ lg00AdvLow_0_7247_rr_w1_1 ++ lg00AdvLow_0_7247_rr_w1_2 ++
      lg00AdvLow_0_7247_rr_w1_3 ++ lg00AdvLow_0_7247_rr_w1_4 ++ lg00AdvLow_0_7247_rr_w1_5)]

noncomputable def lg00AdvLow_0_7248_ri : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [82, 1], 241, 32⟩
  lb := ⟨[-21, -23], [42, 48], [82, 1], 241, 32⟩
  target := ⟨[-8, -10], [17, 21], [82, 1], 241, 32⟩
  scale := 206
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7248_ri_w0_0 ++ lg00AdvLow_0_7248_ri_w0_1 ++ lg00AdvLow_0_7248_ri_w0_2 ++
      lg00AdvLow_0_7248_ri_w0_3 ++ lg00AdvLow_0_7248_ri_w0_4 ++ lg00AdvLow_0_7248_ri_w0_5),
      (lg00AdvLow_0_7248_ri_w1_0 ++ lg00AdvLow_0_7248_ri_w1_1 ++ lg00AdvLow_0_7248_ri_w1_2 ++
      lg00AdvLow_0_7248_ri_w1_3 ++ lg00AdvLow_0_7248_ri_w1_4 ++ lg00AdvLow_0_7248_ri_w1_5)]

noncomputable def lg00AdvLow_0_7249_ri : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [83, 1], 240, 32⟩
  lb := ⟨[-24, -24], [49, 49], [83, 1], 240, 32⟩
  target := ⟨[-8, -11], [18, 23], [83, 1], 240, 32⟩
  scale := 206
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_7249_ri_w0_0 ++ lg00AdvLow_0_7249_ri_w0_1 ++ lg00AdvLow_0_7249_ri_w0_2 ++
      lg00AdvLow_0_7249_ri_w0_3 ++ lg00AdvLow_0_7249_ri_w0_4 ++ lg00AdvLow_0_7249_ri_w0_5),
      (lg00AdvLow_0_7249_ri_w1_0 ++ lg00AdvLow_0_7249_ri_w1_1 ++ lg00AdvLow_0_7249_ri_w1_2 ++
      lg00AdvLow_0_7249_ri_w1_3 ++ lg00AdvLow_0_7249_ri_w1_4 ++ lg00AdvLow_0_7249_ri_w1_5)]

noncomputable def lg00AdvLow_0_7251_ri : PackedAdvice where
  la := ⟨[-14, -19], [29, 39], [86, 1], 242, 32⟩
  lb := ⟨[-21, -23], [42, 48], [86, 1], 242, 32⟩
  target := ⟨[-10, -12], [21, 25], [86, 1], 242, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_7251_ri_w0_0 ++ lg00AdvLow_0_7251_ri_w0_1 ++ lg00AdvLow_0_7251_ri_w0_2 ++
      lg00AdvLow_0_7251_ri_w0_3 ++ lg00AdvLow_0_7251_ri_w0_4 ++ lg00AdvLow_0_7251_ri_w0_5 ++
      lg00AdvLow_0_7251_ri_w0_6), (lg00AdvLow_0_7251_ri_w1_0 ++ lg00AdvLow_0_7251_ri_w1_1 ++
      lg00AdvLow_0_7251_ri_w1_2 ++ lg00AdvLow_0_7251_ri_w1_3 ++ lg00AdvLow_0_7251_ri_w1_4 ++
      lg00AdvLow_0_7251_ri_w1_5 ++ lg00AdvLow_0_7251_ri_w1_6)]


end KAM.LG00Cert
