/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Format
public import KAM.LG00Cert.Data.Leaves
public import KAM.LG00Cert.Data.B0

/-!
# LG00 advice records and books, part 1 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

noncomputable def lg00AdvFull_0_2708_rr : PackedAdvice where
  la := ⟨[-24, -27], [48, 55], [109, 1], 236, 32⟩
  lb := ⟨[-28, -27], [57, 55], [109, 1], 236, 32⟩
  target := ⟨[-24, -27], [50, 55], [109, 1], 236, 32⟩
  scale := 136
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_2708_rr_w0_0 ++ lg00AdvFull_0_2708_rr_w0_1 ++ lg00AdvFull_0_2708_rr_w0_2 ++
      lg00AdvFull_0_2708_rr_w0_3 ++ lg00AdvFull_0_2708_rr_w0_4 ++ lg00AdvFull_0_2708_rr_w0_5 ++
      lg00AdvFull_0_2708_rr_w0_6 ++ lg00AdvFull_0_2708_rr_w0_7), (lg00AdvFull_0_2708_rr_w1_0 ++
      lg00AdvFull_0_2708_rr_w1_1 ++ lg00AdvFull_0_2708_rr_w1_2 ++ lg00AdvFull_0_2708_rr_w1_3 ++
      lg00AdvFull_0_2708_rr_w1_4 ++ lg00AdvFull_0_2708_rr_w1_5 ++ lg00AdvFull_0_2708_rr_w1_6 ++
      lg00AdvFull_0_2708_rr_w1_7), (lg00AdvFull_0_2708_rr_w2_0 ++ lg00AdvFull_0_2708_rr_w2_1 ++
      lg00AdvFull_0_2708_rr_w2_2 ++ lg00AdvFull_0_2708_rr_w2_3 ++ lg00AdvFull_0_2708_rr_w2_4 ++
      lg00AdvFull_0_2708_rr_w2_5 ++ lg00AdvFull_0_2708_rr_w2_6 ++ lg00AdvFull_0_2708_rr_w2_7)]

noncomputable def lg00AdvFull_0_2709_ri : PackedAdvice where
  la := ⟨[-24, -27], [48, 55], [109, 1], 234, 32⟩
  lb := ⟨[-28, -27], [57, 55], [109, 1], 234, 32⟩
  target := ⟨[-26, -27], [53, 55], [109, 1], 234, 32⟩
  scale := 136
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_2709_ri_w0_0 ++ lg00AdvFull_0_2709_ri_w0_1 ++ lg00AdvFull_0_2709_ri_w0_2 ++
      lg00AdvFull_0_2709_ri_w0_3 ++ lg00AdvFull_0_2709_ri_w0_4 ++ lg00AdvFull_0_2709_ri_w0_5 ++
      lg00AdvFull_0_2709_ri_w0_6 ++ lg00AdvFull_0_2709_ri_w0_7), (lg00AdvFull_0_2709_ri_w1_0 ++
      lg00AdvFull_0_2709_ri_w1_1 ++ lg00AdvFull_0_2709_ri_w1_2 ++ lg00AdvFull_0_2709_ri_w1_3 ++
      lg00AdvFull_0_2709_ri_w1_4 ++ lg00AdvFull_0_2709_ri_w1_5 ++ lg00AdvFull_0_2709_ri_w1_6 ++
      lg00AdvFull_0_2709_ri_w1_7), (lg00AdvFull_0_2709_ri_w2_0 ++ lg00AdvFull_0_2709_ri_w2_1 ++
      lg00AdvFull_0_2709_ri_w2_2 ++ lg00AdvFull_0_2709_ri_w2_3 ++ lg00AdvFull_0_2709_ri_w2_4 ++
      lg00AdvFull_0_2709_ri_w2_5 ++ lg00AdvFull_0_2709_ri_w2_6 ++ lg00AdvFull_0_2709_ri_w2_7)]

noncomputable def lg00AdvFull_0_2710_rr : PackedAdvice where
  la := ⟨[-25, -29], [52, 59], [113, 1], 239, 32⟩
  lb := ⟨[-28, -27], [57, 55], [113, 1], 239, 32⟩
  target := ⟨[-26, -28], [53, 57], [113, 1], 239, 32⟩
  scale := 136
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_2710_rr_w0_0 ++ lg00AdvFull_0_2710_rr_w0_1 ++ lg00AdvFull_0_2710_rr_w0_2 ++
      lg00AdvFull_0_2710_rr_w0_3 ++ lg00AdvFull_0_2710_rr_w0_4 ++ lg00AdvFull_0_2710_rr_w0_5 ++
      lg00AdvFull_0_2710_rr_w0_6 ++ lg00AdvFull_0_2710_rr_w0_7 ++ lg00AdvFull_0_2710_rr_w0_8),
      (lg00AdvFull_0_2710_rr_w1_0 ++ lg00AdvFull_0_2710_rr_w1_1 ++ lg00AdvFull_0_2710_rr_w1_2 ++
      lg00AdvFull_0_2710_rr_w1_3 ++ lg00AdvFull_0_2710_rr_w1_4 ++ lg00AdvFull_0_2710_rr_w1_5 ++
      lg00AdvFull_0_2710_rr_w1_6 ++ lg00AdvFull_0_2710_rr_w1_7 ++ lg00AdvFull_0_2710_rr_w1_8),
      (lg00AdvFull_0_2710_rr_w2_0 ++ lg00AdvFull_0_2710_rr_w2_1 ++ lg00AdvFull_0_2710_rr_w2_2 ++
      lg00AdvFull_0_2710_rr_w2_3 ++ lg00AdvFull_0_2710_rr_w2_4 ++ lg00AdvFull_0_2710_rr_w2_5 ++
      lg00AdvFull_0_2710_rr_w2_6 ++ lg00AdvFull_0_2710_rr_w2_7 ++ lg00AdvFull_0_2710_rr_w2_8)]

noncomputable def lg00AdvFull_3_2745_rr : PackedAdvice where
  la := ⟨[-19, -23], [39, 47], [93, 1], 271, 32⟩
  lb := ⟨[-19, -23], [39, 47], [93, 1], 271, 32⟩
  target := ⟨[-30, -34], [61, 69], [93, 1], 271, 32⟩
  scale := 134
  outLog := 133
  rounded :=
    [(lg00AdvFull_3_2745_rr_w0_0 ++ lg00AdvFull_3_2745_rr_w0_1 ++ lg00AdvFull_3_2745_rr_w0_2 ++
      lg00AdvFull_3_2745_rr_w0_3 ++ lg00AdvFull_3_2745_rr_w0_4 ++ lg00AdvFull_3_2745_rr_w0_5 ++
      lg00AdvFull_3_2745_rr_w0_6), (lg00AdvFull_3_2745_rr_w1_0 ++ lg00AdvFull_3_2745_rr_w1_1 ++
      lg00AdvFull_3_2745_rr_w1_2 ++ lg00AdvFull_3_2745_rr_w1_3 ++ lg00AdvFull_3_2745_rr_w1_4 ++
      lg00AdvFull_3_2745_rr_w1_5 ++ lg00AdvFull_3_2745_rr_w1_6), (lg00AdvFull_3_2745_rr_w2_0 ++
      lg00AdvFull_3_2745_rr_w2_1 ++ lg00AdvFull_3_2745_rr_w2_2 ++ lg00AdvFull_3_2745_rr_w2_3 ++
      lg00AdvFull_3_2745_rr_w2_4 ++ lg00AdvFull_3_2745_rr_w2_5 ++ lg00AdvFull_3_2745_rr_w2_6)]

noncomputable def lg00AdvFull_2_0_rr : PackedAdvice where
  la := ⟨[-20, -22], [41, 45], [91, 1], 271, 32⟩
  lb := ⟨[-19, -23], [39, 47], [91, 1], 271, 32⟩
  target := ⟨[-30, -34], [61, 69], [91, 1], 271, 32⟩
  scale := 134
  outLog := 133
  rounded :=
    [(lg00AdvFull_2_0_rr_w0_0 ++ lg00AdvFull_2_0_rr_w0_1 ++ lg00AdvFull_2_0_rr_w0_2 ++
      lg00AdvFull_2_0_rr_w0_3 ++ lg00AdvFull_2_0_rr_w0_4 ++ lg00AdvFull_2_0_rr_w0_5 ++
      lg00AdvFull_2_0_rr_w0_6), (lg00AdvFull_2_0_rr_w1_0 ++ lg00AdvFull_2_0_rr_w1_1 ++
      lg00AdvFull_2_0_rr_w1_2 ++ lg00AdvFull_2_0_rr_w1_3 ++ lg00AdvFull_2_0_rr_w1_4 ++
      lg00AdvFull_2_0_rr_w1_5 ++ lg00AdvFull_2_0_rr_w1_6), (lg00AdvFull_2_0_rr_w2_0 ++
      lg00AdvFull_2_0_rr_w2_1 ++ lg00AdvFull_2_0_rr_w2_2 ++ lg00AdvFull_2_0_rr_w2_3 ++
      lg00AdvFull_2_0_rr_w2_4 ++ lg00AdvFull_2_0_rr_w2_5 ++ lg00AdvFull_2_0_rr_w2_6)]

noncomputable def lg00AdvFull_3_2772_rr : PackedAdvice where
  la := ⟨[-22, -28], [45, 57], [113, 1], 271, 32⟩
  lb := ⟨[-22, -28], [45, 57], [113, 1], 271, 32⟩
  target := ⟨[-34, -44], [69, 89], [113, 1], 271, 32⟩
  scale := 134
  outLog := 129
  rounded :=
    [(lg00AdvFull_3_2772_rr_w0_0 ++ lg00AdvFull_3_2772_rr_w0_1 ++ lg00AdvFull_3_2772_rr_w0_2 ++
      lg00AdvFull_3_2772_rr_w0_3 ++ lg00AdvFull_3_2772_rr_w0_4 ++ lg00AdvFull_3_2772_rr_w0_5 ++
      lg00AdvFull_3_2772_rr_w0_6 ++ lg00AdvFull_3_2772_rr_w0_7 ++ lg00AdvFull_3_2772_rr_w0_8),
      (lg00AdvFull_3_2772_rr_w1_0 ++ lg00AdvFull_3_2772_rr_w1_1 ++ lg00AdvFull_3_2772_rr_w1_2 ++
      lg00AdvFull_3_2772_rr_w1_3 ++ lg00AdvFull_3_2772_rr_w1_4 ++ lg00AdvFull_3_2772_rr_w1_5 ++
      lg00AdvFull_3_2772_rr_w1_6 ++ lg00AdvFull_3_2772_rr_w1_7 ++ lg00AdvFull_3_2772_rr_w1_8),
      (lg00AdvFull_3_2772_rr_w2_0 ++ lg00AdvFull_3_2772_rr_w2_1 ++ lg00AdvFull_3_2772_rr_w2_2 ++
      lg00AdvFull_3_2772_rr_w2_3 ++ lg00AdvFull_3_2772_rr_w2_4 ++ lg00AdvFull_3_2772_rr_w2_5 ++
      lg00AdvFull_3_2772_rr_w2_6 ++ lg00AdvFull_3_2772_rr_w2_7 ++ lg00AdvFull_3_2772_rr_w2_8)]

noncomputable def lg00AdvFull_2_1_rr : PackedAdvice where
  la := ⟨[-23, -29], [47, 59], [115, 1], 271, 32⟩
  lb := ⟨[-22, -28], [45, 57], [115, 1], 271, 32⟩
  target := ⟨[-35, -45], [71, 91], [115, 1], 271, 32⟩
  scale := 134
  outLog := 130
  rounded :=
    [(lg00AdvFull_2_1_rr_w0_0 ++ lg00AdvFull_2_1_rr_w0_1 ++ lg00AdvFull_2_1_rr_w0_2 ++
      lg00AdvFull_2_1_rr_w0_3 ++ lg00AdvFull_2_1_rr_w0_4 ++ lg00AdvFull_2_1_rr_w0_5 ++
      lg00AdvFull_2_1_rr_w0_6 ++ lg00AdvFull_2_1_rr_w0_7 ++ lg00AdvFull_2_1_rr_w0_8),
      (lg00AdvFull_2_1_rr_w1_0 ++ lg00AdvFull_2_1_rr_w1_1 ++ lg00AdvFull_2_1_rr_w1_2 ++
      lg00AdvFull_2_1_rr_w1_3 ++ lg00AdvFull_2_1_rr_w1_4 ++ lg00AdvFull_2_1_rr_w1_5 ++
      lg00AdvFull_2_1_rr_w1_6 ++ lg00AdvFull_2_1_rr_w1_7 ++ lg00AdvFull_2_1_rr_w1_8),
      (lg00AdvFull_2_1_rr_w2_0 ++ lg00AdvFull_2_1_rr_w2_1 ++ lg00AdvFull_2_1_rr_w2_2 ++
      lg00AdvFull_2_1_rr_w2_3 ++ lg00AdvFull_2_1_rr_w2_4 ++ lg00AdvFull_2_1_rr_w2_5 ++
      lg00AdvFull_2_1_rr_w2_6 ++ lg00AdvFull_2_1_rr_w2_7 ++ lg00AdvFull_2_1_rr_w2_8)]

noncomputable def lg00AdvFull_0_2792_rr : PackedAdvice where
  la := ⟨[-19, -23], [39, 47], [103, 1], 271, 32⟩
  lb := ⟨[-22, -28], [45, 57], [103, 1], 271, 32⟩
  target := ⟨[-32, -39], [65, 79], [103, 1], 271, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_2792_rr_w0_0 ++ lg00AdvFull_0_2792_rr_w0_1 ++ lg00AdvFull_0_2792_rr_w0_2 ++
      lg00AdvFull_0_2792_rr_w0_3 ++ lg00AdvFull_0_2792_rr_w0_4 ++ lg00AdvFull_0_2792_rr_w0_5 ++
      lg00AdvFull_0_2792_rr_w0_6 ++ lg00AdvFull_0_2792_rr_w0_7), (lg00AdvFull_0_2792_rr_w1_0 ++
      lg00AdvFull_0_2792_rr_w1_1 ++ lg00AdvFull_0_2792_rr_w1_2 ++ lg00AdvFull_0_2792_rr_w1_3 ++
      lg00AdvFull_0_2792_rr_w1_4 ++ lg00AdvFull_0_2792_rr_w1_5 ++ lg00AdvFull_0_2792_rr_w1_6 ++
      lg00AdvFull_0_2792_rr_w1_7), (lg00AdvFull_0_2792_rr_w2_0 ++ lg00AdvFull_0_2792_rr_w2_1 ++
      lg00AdvFull_0_2792_rr_w2_2 ++ lg00AdvFull_0_2792_rr_w2_3 ++ lg00AdvFull_0_2792_rr_w2_4 ++
      lg00AdvFull_0_2792_rr_w2_5 ++ lg00AdvFull_0_2792_rr_w2_6 ++ lg00AdvFull_0_2792_rr_w2_7)]

noncomputable def lg00AdvFull_0_2793_rr : PackedAdvice where
  la := ⟨[-20, -22], [41, 45], [101, 1], 272, 32⟩
  lb := ⟨[-22, -28], [45, 57], [101, 1], 272, 32⟩
  target := ⟨[-33, -40], [66, 81], [101, 1], 272, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_2793_rr_w0_0 ++ lg00AdvFull_0_2793_rr_w0_1 ++ lg00AdvFull_0_2793_rr_w0_2 ++
      lg00AdvFull_0_2793_rr_w0_3 ++ lg00AdvFull_0_2793_rr_w0_4 ++ lg00AdvFull_0_2793_rr_w0_5 ++
      lg00AdvFull_0_2793_rr_w0_6 ++ lg00AdvFull_0_2793_rr_w0_7), (lg00AdvFull_0_2793_rr_w1_0 ++
      lg00AdvFull_0_2793_rr_w1_1 ++ lg00AdvFull_0_2793_rr_w1_2 ++ lg00AdvFull_0_2793_rr_w1_3 ++
      lg00AdvFull_0_2793_rr_w1_4 ++ lg00AdvFull_0_2793_rr_w1_5 ++ lg00AdvFull_0_2793_rr_w1_6 ++
      lg00AdvFull_0_2793_rr_w1_7), (lg00AdvFull_0_2793_rr_w2_0 ++ lg00AdvFull_0_2793_rr_w2_1 ++
      lg00AdvFull_0_2793_rr_w2_2 ++ lg00AdvFull_0_2793_rr_w2_3 ++ lg00AdvFull_0_2793_rr_w2_4 ++
      lg00AdvFull_0_2793_rr_w2_5 ++ lg00AdvFull_0_2793_rr_w2_6 ++ lg00AdvFull_0_2793_rr_w2_7)]

noncomputable def lg00AdvFull_0_2794_rr : PackedAdvice where
  la := ⟨[-19, -23], [39, 47], [105, 1], 273, 32⟩
  lb := ⟨[-23, -29], [47, 59], [105, 1], 273, 32⟩
  target := ⟨[-34, -41], [69, 83], [105, 1], 273, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_2794_rr_w0_0 ++ lg00AdvFull_0_2794_rr_w0_1 ++ lg00AdvFull_0_2794_rr_w0_2 ++
      lg00AdvFull_0_2794_rr_w0_3 ++ lg00AdvFull_0_2794_rr_w0_4 ++ lg00AdvFull_0_2794_rr_w0_5 ++
      lg00AdvFull_0_2794_rr_w0_6 ++ lg00AdvFull_0_2794_rr_w0_7), (lg00AdvFull_0_2794_rr_w1_0 ++
      lg00AdvFull_0_2794_rr_w1_1 ++ lg00AdvFull_0_2794_rr_w1_2 ++ lg00AdvFull_0_2794_rr_w1_3 ++
      lg00AdvFull_0_2794_rr_w1_4 ++ lg00AdvFull_0_2794_rr_w1_5 ++ lg00AdvFull_0_2794_rr_w1_6 ++
      lg00AdvFull_0_2794_rr_w1_7), (lg00AdvFull_0_2794_rr_w2_0 ++ lg00AdvFull_0_2794_rr_w2_1 ++
      lg00AdvFull_0_2794_rr_w2_2 ++ lg00AdvFull_0_2794_rr_w2_3 ++ lg00AdvFull_0_2794_rr_w2_4 ++
      lg00AdvFull_0_2794_rr_w2_5 ++ lg00AdvFull_0_2794_rr_w2_6 ++ lg00AdvFull_0_2794_rr_w2_7)]

noncomputable def lg00AdvFull_1_5_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 267, 32⟩
  lb := ⟨[-22, -29], [46, 58], [108, 1], 267, 32⟩
  target := ⟨[-34, -46], [71, 90], [108, 1], 267, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_5_0_ir_w0_0 ++ lg00AdvFull_1_5_0_ir_w0_1 ++ lg00AdvFull_1_5_0_ir_w0_2 ++
      lg00AdvFull_1_5_0_ir_w0_3 ++ lg00AdvFull_1_5_0_ir_w0_4 ++ lg00AdvFull_1_5_0_ir_w0_5 ++
      lg00AdvFull_1_5_0_ir_w0_6 ++ lg00AdvFull_1_5_0_ir_w0_7), (lg00AdvFull_1_5_0_ir_w1_0 ++
      lg00AdvFull_1_5_0_ir_w1_1 ++ lg00AdvFull_1_5_0_ir_w1_2 ++ lg00AdvFull_1_5_0_ir_w1_3 ++
      lg00AdvFull_1_5_0_ir_w1_4 ++ lg00AdvFull_1_5_0_ir_w1_5 ++ lg00AdvFull_1_5_0_ir_w1_6 ++
      lg00AdvFull_1_5_0_ir_w1_7), (lg00AdvFull_1_5_0_ir_w2_0 ++ lg00AdvFull_1_5_0_ir_w2_1 ++
      lg00AdvFull_1_5_0_ir_w2_2 ++ lg00AdvFull_1_5_0_ir_w2_3 ++ lg00AdvFull_1_5_0_ir_w2_4 ++
      lg00AdvFull_1_5_0_ir_w2_5 ++ lg00AdvFull_1_5_0_ir_w2_6 ++ lg00AdvFull_1_5_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_5_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 267, 32⟩
  lb := ⟨[-22, -29], [46, 58], [108, 1], 267, 32⟩
  target := ⟨[-34, -47], [71, 93], [108, 1], 267, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_5_1_ir_w0_0 ++ lg00AdvFull_1_5_1_ir_w0_1 ++ lg00AdvFull_1_5_1_ir_w0_2 ++
      lg00AdvFull_1_5_1_ir_w0_3 ++ lg00AdvFull_1_5_1_ir_w0_4 ++ lg00AdvFull_1_5_1_ir_w0_5 ++
      lg00AdvFull_1_5_1_ir_w0_6 ++ lg00AdvFull_1_5_1_ir_w0_7), (lg00AdvFull_1_5_1_ir_w1_0 ++
      lg00AdvFull_1_5_1_ir_w1_1 ++ lg00AdvFull_1_5_1_ir_w1_2 ++ lg00AdvFull_1_5_1_ir_w1_3 ++
      lg00AdvFull_1_5_1_ir_w1_4 ++ lg00AdvFull_1_5_1_ir_w1_5 ++ lg00AdvFull_1_5_1_ir_w1_6 ++
      lg00AdvFull_1_5_1_ir_w1_7), (lg00AdvFull_1_5_1_ir_w2_0 ++ lg00AdvFull_1_5_1_ir_w2_1 ++
      lg00AdvFull_1_5_1_ir_w2_2 ++ lg00AdvFull_1_5_1_ir_w2_3 ++ lg00AdvFull_1_5_1_ir_w2_4 ++
      lg00AdvFull_1_5_1_ir_w2_5 ++ lg00AdvFull_1_5_1_ir_w2_6 ++ lg00AdvFull_1_5_1_ir_w2_7)]

noncomputable def lg00AdvFull_1_6_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [109, 1], 267, 32⟩
  lb := ⟨[-23, -28], [46, 59], [109, 1], 267, 32⟩
  target := ⟨[-36, -44], [71, 92], [109, 1], 267, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_6_0_ir_w0_0 ++ lg00AdvFull_1_6_0_ir_w0_1 ++ lg00AdvFull_1_6_0_ir_w0_2 ++
      lg00AdvFull_1_6_0_ir_w0_3 ++ lg00AdvFull_1_6_0_ir_w0_4 ++ lg00AdvFull_1_6_0_ir_w0_5 ++
      lg00AdvFull_1_6_0_ir_w0_6 ++ lg00AdvFull_1_6_0_ir_w0_7), (lg00AdvFull_1_6_0_ir_w1_0 ++
      lg00AdvFull_1_6_0_ir_w1_1 ++ lg00AdvFull_1_6_0_ir_w1_2 ++ lg00AdvFull_1_6_0_ir_w1_3 ++
      lg00AdvFull_1_6_0_ir_w1_4 ++ lg00AdvFull_1_6_0_ir_w1_5 ++ lg00AdvFull_1_6_0_ir_w1_6 ++
      lg00AdvFull_1_6_0_ir_w1_7), (lg00AdvFull_1_6_0_ir_w2_0 ++ lg00AdvFull_1_6_0_ir_w2_1 ++
      lg00AdvFull_1_6_0_ir_w2_2 ++ lg00AdvFull_1_6_0_ir_w2_3 ++ lg00AdvFull_1_6_0_ir_w2_4 ++
      lg00AdvFull_1_6_0_ir_w2_5 ++ lg00AdvFull_1_6_0_ir_w2_6 ++ lg00AdvFull_1_6_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_6_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [109, 1], 267, 32⟩
  lb := ⟨[-23, -28], [46, 59], [109, 1], 267, 32⟩
  target := ⟨[-36, -45], [71, 93], [109, 1], 267, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_6_1_ir_w0_0 ++ lg00AdvFull_1_6_1_ir_w0_1 ++ lg00AdvFull_1_6_1_ir_w0_2 ++
      lg00AdvFull_1_6_1_ir_w0_3 ++ lg00AdvFull_1_6_1_ir_w0_4 ++ lg00AdvFull_1_6_1_ir_w0_5 ++
      lg00AdvFull_1_6_1_ir_w0_6 ++ lg00AdvFull_1_6_1_ir_w0_7), (lg00AdvFull_1_6_1_ir_w1_0 ++
      lg00AdvFull_1_6_1_ir_w1_1 ++ lg00AdvFull_1_6_1_ir_w1_2 ++ lg00AdvFull_1_6_1_ir_w1_3 ++
      lg00AdvFull_1_6_1_ir_w1_4 ++ lg00AdvFull_1_6_1_ir_w1_5 ++ lg00AdvFull_1_6_1_ir_w1_6 ++
      lg00AdvFull_1_6_1_ir_w1_7), (lg00AdvFull_1_6_1_ir_w2_0 ++ lg00AdvFull_1_6_1_ir_w2_1 ++
      lg00AdvFull_1_6_1_ir_w2_2 ++ lg00AdvFull_1_6_1_ir_w2_3 ++ lg00AdvFull_1_6_1_ir_w2_4 ++
      lg00AdvFull_1_6_1_ir_w2_5 ++ lg00AdvFull_1_6_1_ir_w2_6 ++ lg00AdvFull_1_6_1_ir_w2_7)]

noncomputable def lg00AdvFull_1_4_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [111, 1], 268, 32⟩
  lb := ⟨[-22, -32], [48, 61], [111, 1], 268, 32⟩
  target := ⟨[-36, -49], [76, 96], [111, 1], 268, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_4_0_ir_w0_0 ++ lg00AdvFull_1_4_0_ir_w0_1 ++ lg00AdvFull_1_4_0_ir_w0_2 ++
      lg00AdvFull_1_4_0_ir_w0_3 ++ lg00AdvFull_1_4_0_ir_w0_4 ++ lg00AdvFull_1_4_0_ir_w0_5 ++
      lg00AdvFull_1_4_0_ir_w0_6 ++ lg00AdvFull_1_4_0_ir_w0_7), (lg00AdvFull_1_4_0_ir_w1_0 ++
      lg00AdvFull_1_4_0_ir_w1_1 ++ lg00AdvFull_1_4_0_ir_w1_2 ++ lg00AdvFull_1_4_0_ir_w1_3 ++
      lg00AdvFull_1_4_0_ir_w1_4 ++ lg00AdvFull_1_4_0_ir_w1_5 ++ lg00AdvFull_1_4_0_ir_w1_6 ++
      lg00AdvFull_1_4_0_ir_w1_7), (lg00AdvFull_1_4_0_ir_w2_0 ++ lg00AdvFull_1_4_0_ir_w2_1 ++
      lg00AdvFull_1_4_0_ir_w2_2 ++ lg00AdvFull_1_4_0_ir_w2_3 ++ lg00AdvFull_1_4_0_ir_w2_4 ++
      lg00AdvFull_1_4_0_ir_w2_5 ++ lg00AdvFull_1_4_0_ir_w2_6 ++ lg00AdvFull_1_4_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_4_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [111, 1], 268, 32⟩
  lb := ⟨[-22, -32], [48, 61], [111, 1], 268, 32⟩
  target := ⟨[-35, -49], [74, 96], [111, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_4_1_ir_w0_0 ++ lg00AdvFull_1_4_1_ir_w0_1 ++ lg00AdvFull_1_4_1_ir_w0_2 ++
      lg00AdvFull_1_4_1_ir_w0_3 ++ lg00AdvFull_1_4_1_ir_w0_4 ++ lg00AdvFull_1_4_1_ir_w0_5 ++
      lg00AdvFull_1_4_1_ir_w0_6 ++ lg00AdvFull_1_4_1_ir_w0_7), (lg00AdvFull_1_4_1_ir_w1_0 ++
      lg00AdvFull_1_4_1_ir_w1_1 ++ lg00AdvFull_1_4_1_ir_w1_2 ++ lg00AdvFull_1_4_1_ir_w1_3 ++
      lg00AdvFull_1_4_1_ir_w1_4 ++ lg00AdvFull_1_4_1_ir_w1_5 ++ lg00AdvFull_1_4_1_ir_w1_6 ++
      lg00AdvFull_1_4_1_ir_w1_7), (lg00AdvFull_1_4_1_ir_w2_0 ++ lg00AdvFull_1_4_1_ir_w2_1 ++
      lg00AdvFull_1_4_1_ir_w2_2 ++ lg00AdvFull_1_4_1_ir_w2_3 ++ lg00AdvFull_1_4_1_ir_w2_4 ++
      lg00AdvFull_1_4_1_ir_w2_5 ++ lg00AdvFull_1_4_1_ir_w2_6 ++ lg00AdvFull_1_4_1_ir_w2_7)]

noncomputable def lg00AdvFull_1_7_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [112, 1], 269, 32⟩
  lb := ⟨[-25, -29], [49, 62], [112, 1], 269, 32⟩
  target := ⟨[-38, -45], [74, 95], [112, 1], 269, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_7_0_ir_w0_0 ++ lg00AdvFull_1_7_0_ir_w0_1 ++ lg00AdvFull_1_7_0_ir_w0_2 ++
      lg00AdvFull_1_7_0_ir_w0_3 ++ lg00AdvFull_1_7_0_ir_w0_4 ++ lg00AdvFull_1_7_0_ir_w0_5 ++
      lg00AdvFull_1_7_0_ir_w0_6 ++ lg00AdvFull_1_7_0_ir_w0_7), (lg00AdvFull_1_7_0_ir_w1_0 ++
      lg00AdvFull_1_7_0_ir_w1_1 ++ lg00AdvFull_1_7_0_ir_w1_2 ++ lg00AdvFull_1_7_0_ir_w1_3 ++
      lg00AdvFull_1_7_0_ir_w1_4 ++ lg00AdvFull_1_7_0_ir_w1_5 ++ lg00AdvFull_1_7_0_ir_w1_6 ++
      lg00AdvFull_1_7_0_ir_w1_7), (lg00AdvFull_1_7_0_ir_w2_0 ++ lg00AdvFull_1_7_0_ir_w2_1 ++
      lg00AdvFull_1_7_0_ir_w2_2 ++ lg00AdvFull_1_7_0_ir_w2_3 ++ lg00AdvFull_1_7_0_ir_w2_4 ++
      lg00AdvFull_1_7_0_ir_w2_5 ++ lg00AdvFull_1_7_0_ir_w2_6 ++ lg00AdvFull_1_7_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_7_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [112, 1], 269, 32⟩
  lb := ⟨[-25, -29], [49, 62], [112, 1], 269, 32⟩
  target := ⟨[-39, -46], [76, 97], [112, 1], 269, 32⟩
  scale := 134
  outLog := 130
  rounded :=
    [(lg00AdvFull_1_7_1_ir_w0_0 ++ lg00AdvFull_1_7_1_ir_w0_1 ++ lg00AdvFull_1_7_1_ir_w0_2 ++
      lg00AdvFull_1_7_1_ir_w0_3 ++ lg00AdvFull_1_7_1_ir_w0_4 ++ lg00AdvFull_1_7_1_ir_w0_5 ++
      lg00AdvFull_1_7_1_ir_w0_6 ++ lg00AdvFull_1_7_1_ir_w0_7), (lg00AdvFull_1_7_1_ir_w1_0 ++
      lg00AdvFull_1_7_1_ir_w1_1 ++ lg00AdvFull_1_7_1_ir_w1_2 ++ lg00AdvFull_1_7_1_ir_w1_3 ++
      lg00AdvFull_1_7_1_ir_w1_4 ++ lg00AdvFull_1_7_1_ir_w1_5 ++ lg00AdvFull_1_7_1_ir_w1_6 ++
      lg00AdvFull_1_7_1_ir_w1_7), (lg00AdvFull_1_7_1_ir_w2_0 ++ lg00AdvFull_1_7_1_ir_w2_1 ++
      lg00AdvFull_1_7_1_ir_w2_2 ++ lg00AdvFull_1_7_1_ir_w2_3 ++ lg00AdvFull_1_7_1_ir_w2_4 ++
      lg00AdvFull_1_7_1_ir_w2_5 ++ lg00AdvFull_1_7_1_ir_w2_6 ++ lg00AdvFull_1_7_1_ir_w2_7)]

noncomputable def lg00AdvFull_0_3617_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [121, 1], 251, 32⟩
  lb := ⟨[-25, -35], [51, 71], [121, 1], 251, 32⟩
  target := ⟨[-30, -41], [61, 83], [121, 1], 251, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_3617_rr_w0_0 ++ lg00AdvFull_0_3617_rr_w0_1 ++ lg00AdvFull_0_3617_rr_w0_2 ++
      lg00AdvFull_0_3617_rr_w0_3 ++ lg00AdvFull_0_3617_rr_w0_4 ++ lg00AdvFull_0_3617_rr_w0_5 ++
      lg00AdvFull_0_3617_rr_w0_6 ++ lg00AdvFull_0_3617_rr_w0_7 ++ lg00AdvFull_0_3617_rr_w0_8),
      (lg00AdvFull_0_3617_rr_w1_0 ++ lg00AdvFull_0_3617_rr_w1_1 ++ lg00AdvFull_0_3617_rr_w1_2 ++
      lg00AdvFull_0_3617_rr_w1_3 ++ lg00AdvFull_0_3617_rr_w1_4 ++ lg00AdvFull_0_3617_rr_w1_5 ++
      lg00AdvFull_0_3617_rr_w1_6 ++ lg00AdvFull_0_3617_rr_w1_7 ++ lg00AdvFull_0_3617_rr_w1_8),
      (lg00AdvFull_0_3617_rr_w2_0 ++ lg00AdvFull_0_3617_rr_w2_1 ++ lg00AdvFull_0_3617_rr_w2_2 ++
      lg00AdvFull_0_3617_rr_w2_3 ++ lg00AdvFull_0_3617_rr_w2_4 ++ lg00AdvFull_0_3617_rr_w2_5 ++
      lg00AdvFull_0_3617_rr_w2_6 ++ lg00AdvFull_0_3617_rr_w2_7 ++ lg00AdvFull_0_3617_rr_w2_8)]

noncomputable def lg00AdvFull_0_3618_ri : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [121, 1], 251, 32⟩
  lb := ⟨[-25, -35], [51, 71], [121, 1], 251, 32⟩
  target := ⟨[-30, -41], [61, 83], [121, 1], 251, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_3618_ri_w0_0 ++ lg00AdvFull_0_3618_ri_w0_1 ++ lg00AdvFull_0_3618_ri_w0_2 ++
      lg00AdvFull_0_3618_ri_w0_3 ++ lg00AdvFull_0_3618_ri_w0_4 ++ lg00AdvFull_0_3618_ri_w0_5 ++
      lg00AdvFull_0_3618_ri_w0_6 ++ lg00AdvFull_0_3618_ri_w0_7 ++ lg00AdvFull_0_3618_ri_w0_8),
      (lg00AdvFull_0_3618_ri_w1_0 ++ lg00AdvFull_0_3618_ri_w1_1 ++ lg00AdvFull_0_3618_ri_w1_2 ++
      lg00AdvFull_0_3618_ri_w1_3 ++ lg00AdvFull_0_3618_ri_w1_4 ++ lg00AdvFull_0_3618_ri_w1_5 ++
      lg00AdvFull_0_3618_ri_w1_6 ++ lg00AdvFull_0_3618_ri_w1_7 ++ lg00AdvFull_0_3618_ri_w1_8),
      (lg00AdvFull_0_3618_ri_w2_0 ++ lg00AdvFull_0_3618_ri_w2_1 ++ lg00AdvFull_0_3618_ri_w2_2 ++
      lg00AdvFull_0_3618_ri_w2_3 ++ lg00AdvFull_0_3618_ri_w2_4 ++ lg00AdvFull_0_3618_ri_w2_5 ++
      lg00AdvFull_0_3618_ri_w2_6 ++ lg00AdvFull_0_3618_ri_w2_7 ++ lg00AdvFull_0_3618_ri_w2_8)]

noncomputable def lg00AdvFull_0_3619_ri : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [121, 1], 251, 32⟩
  lb := ⟨[-25, -35], [51, 71], [121, 1], 251, 32⟩
  target := ⟨[-31, -42], [62, 85], [121, 1], 251, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_3619_ri_w0_0 ++ lg00AdvFull_0_3619_ri_w0_1 ++ lg00AdvFull_0_3619_ri_w0_2 ++
      lg00AdvFull_0_3619_ri_w0_3 ++ lg00AdvFull_0_3619_ri_w0_4 ++ lg00AdvFull_0_3619_ri_w0_5 ++
      lg00AdvFull_0_3619_ri_w0_6 ++ lg00AdvFull_0_3619_ri_w0_7 ++ lg00AdvFull_0_3619_ri_w0_8),
      (lg00AdvFull_0_3619_ri_w1_0 ++ lg00AdvFull_0_3619_ri_w1_1 ++ lg00AdvFull_0_3619_ri_w1_2 ++
      lg00AdvFull_0_3619_ri_w1_3 ++ lg00AdvFull_0_3619_ri_w1_4 ++ lg00AdvFull_0_3619_ri_w1_5 ++
      lg00AdvFull_0_3619_ri_w1_6 ++ lg00AdvFull_0_3619_ri_w1_7 ++ lg00AdvFull_0_3619_ri_w1_8),
      (lg00AdvFull_0_3619_ri_w2_0 ++ lg00AdvFull_0_3619_ri_w2_1 ++ lg00AdvFull_0_3619_ri_w2_2 ++
      lg00AdvFull_0_3619_ri_w2_3 ++ lg00AdvFull_0_3619_ri_w2_4 ++ lg00AdvFull_0_3619_ri_w2_5 ++
      lg00AdvFull_0_3619_ri_w2_6 ++ lg00AdvFull_0_3619_ri_w2_7 ++ lg00AdvFull_0_3619_ri_w2_8)]

noncomputable def lg00AdvFull_0_3674_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 250, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 250, 32⟩
  target := ⟨[-26, -32], [53, 65], [101, 1], 250, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_3674_rr_w0_0 ++ lg00AdvFull_0_3674_rr_w0_1 ++ lg00AdvFull_0_3674_rr_w0_2 ++
      lg00AdvFull_0_3674_rr_w0_3 ++ lg00AdvFull_0_3674_rr_w0_4 ++ lg00AdvFull_0_3674_rr_w0_5 ++
      lg00AdvFull_0_3674_rr_w0_6 ++ lg00AdvFull_0_3674_rr_w0_7), (lg00AdvFull_0_3674_rr_w1_0 ++
      lg00AdvFull_0_3674_rr_w1_1 ++ lg00AdvFull_0_3674_rr_w1_2 ++ lg00AdvFull_0_3674_rr_w1_3 ++
      lg00AdvFull_0_3674_rr_w1_4 ++ lg00AdvFull_0_3674_rr_w1_5 ++ lg00AdvFull_0_3674_rr_w1_6 ++
      lg00AdvFull_0_3674_rr_w1_7), (lg00AdvFull_0_3674_rr_w2_0 ++ lg00AdvFull_0_3674_rr_w2_1 ++
      lg00AdvFull_0_3674_rr_w2_2 ++ lg00AdvFull_0_3674_rr_w2_3 ++ lg00AdvFull_0_3674_rr_w2_4 ++
      lg00AdvFull_0_3674_rr_w2_5 ++ lg00AdvFull_0_3674_rr_w2_6 ++ lg00AdvFull_0_3674_rr_w2_7)]

noncomputable def lg00AdvFull_1_3_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-23, -33], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-36, -51], [77, 98], [113, 1], 269, 32⟩
  scale := 133
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_3_0_ir_w0_0 ++ lg00AdvFull_1_3_0_ir_w0_1 ++ lg00AdvFull_1_3_0_ir_w0_2 ++
      lg00AdvFull_1_3_0_ir_w0_3 ++ lg00AdvFull_1_3_0_ir_w0_4 ++ lg00AdvFull_1_3_0_ir_w0_5 ++
      lg00AdvFull_1_3_0_ir_w0_6 ++ lg00AdvFull_1_3_0_ir_w0_7 ++ lg00AdvFull_1_3_0_ir_w0_8),
      (lg00AdvFull_1_3_0_ir_w1_0 ++ lg00AdvFull_1_3_0_ir_w1_1 ++ lg00AdvFull_1_3_0_ir_w1_2 ++
      lg00AdvFull_1_3_0_ir_w1_3 ++ lg00AdvFull_1_3_0_ir_w1_4 ++ lg00AdvFull_1_3_0_ir_w1_5 ++
      lg00AdvFull_1_3_0_ir_w1_6 ++ lg00AdvFull_1_3_0_ir_w1_7 ++ lg00AdvFull_1_3_0_ir_w1_8),
      (lg00AdvFull_1_3_0_ir_w2_0 ++ lg00AdvFull_1_3_0_ir_w2_1 ++ lg00AdvFull_1_3_0_ir_w2_2 ++
      lg00AdvFull_1_3_0_ir_w2_3 ++ lg00AdvFull_1_3_0_ir_w2_4 ++ lg00AdvFull_1_3_0_ir_w2_5 ++
      lg00AdvFull_1_3_0_ir_w2_6 ++ lg00AdvFull_1_3_0_ir_w2_7 ++ lg00AdvFull_1_3_0_ir_w2_8)]

noncomputable def lg00AdvFull_1_3_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-23, -33], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-36, -51], [77, 98], [113, 1], 269, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_3_1_ir_w0_0 ++ lg00AdvFull_1_3_1_ir_w0_1 ++ lg00AdvFull_1_3_1_ir_w0_2 ++
      lg00AdvFull_1_3_1_ir_w0_3 ++ lg00AdvFull_1_3_1_ir_w0_4 ++ lg00AdvFull_1_3_1_ir_w0_5 ++
      lg00AdvFull_1_3_1_ir_w0_6 ++ lg00AdvFull_1_3_1_ir_w0_7 ++ lg00AdvFull_1_3_1_ir_w0_8),
      (lg00AdvFull_1_3_1_ir_w1_0 ++ lg00AdvFull_1_3_1_ir_w1_1 ++ lg00AdvFull_1_3_1_ir_w1_2 ++
      lg00AdvFull_1_3_1_ir_w1_3 ++ lg00AdvFull_1_3_1_ir_w1_4 ++ lg00AdvFull_1_3_1_ir_w1_5 ++
      lg00AdvFull_1_3_1_ir_w1_6 ++ lg00AdvFull_1_3_1_ir_w1_7 ++ lg00AdvFull_1_3_1_ir_w1_8),
      (lg00AdvFull_1_3_1_ir_w2_0 ++ lg00AdvFull_1_3_1_ir_w2_1 ++ lg00AdvFull_1_3_1_ir_w2_2 ++
      lg00AdvFull_1_3_1_ir_w2_3 ++ lg00AdvFull_1_3_1_ir_w2_4 ++ lg00AdvFull_1_3_1_ir_w2_5 ++
      lg00AdvFull_1_3_1_ir_w2_6 ++ lg00AdvFull_1_3_1_ir_w2_7 ++ lg00AdvFull_1_3_1_ir_w2_8)]

noncomputable def lg00AdvFull_1_8_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [114, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 64], [114, 1], 269, 32⟩
  target := ⟨[-40, -46], [77, 98], [114, 1], 269, 32⟩
  scale := 133
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_8_0_ir_w0_0 ++ lg00AdvFull_1_8_0_ir_w0_1 ++ lg00AdvFull_1_8_0_ir_w0_2 ++
      lg00AdvFull_1_8_0_ir_w0_3 ++ lg00AdvFull_1_8_0_ir_w0_4 ++ lg00AdvFull_1_8_0_ir_w0_5 ++
      lg00AdvFull_1_8_0_ir_w0_6 ++ lg00AdvFull_1_8_0_ir_w0_7 ++ lg00AdvFull_1_8_0_ir_w0_8),
      (lg00AdvFull_1_8_0_ir_w1_0 ++ lg00AdvFull_1_8_0_ir_w1_1 ++ lg00AdvFull_1_8_0_ir_w1_2 ++
      lg00AdvFull_1_8_0_ir_w1_3 ++ lg00AdvFull_1_8_0_ir_w1_4 ++ lg00AdvFull_1_8_0_ir_w1_5 ++
      lg00AdvFull_1_8_0_ir_w1_6 ++ lg00AdvFull_1_8_0_ir_w1_7 ++ lg00AdvFull_1_8_0_ir_w1_8),
      (lg00AdvFull_1_8_0_ir_w2_0 ++ lg00AdvFull_1_8_0_ir_w2_1 ++ lg00AdvFull_1_8_0_ir_w2_2 ++
      lg00AdvFull_1_8_0_ir_w2_3 ++ lg00AdvFull_1_8_0_ir_w2_4 ++ lg00AdvFull_1_8_0_ir_w2_5 ++
      lg00AdvFull_1_8_0_ir_w2_6 ++ lg00AdvFull_1_8_0_ir_w2_7 ++ lg00AdvFull_1_8_0_ir_w2_8)]

noncomputable def lg00AdvFull_1_8_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [114, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 64], [114, 1], 269, 32⟩
  target := ⟨[-40, -46], [77, 99], [114, 1], 269, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_8_1_ir_w0_0 ++ lg00AdvFull_1_8_1_ir_w0_1 ++ lg00AdvFull_1_8_1_ir_w0_2 ++
      lg00AdvFull_1_8_1_ir_w0_3 ++ lg00AdvFull_1_8_1_ir_w0_4 ++ lg00AdvFull_1_8_1_ir_w0_5 ++
      lg00AdvFull_1_8_1_ir_w0_6 ++ lg00AdvFull_1_8_1_ir_w0_7 ++ lg00AdvFull_1_8_1_ir_w0_8),
      (lg00AdvFull_1_8_1_ir_w1_0 ++ lg00AdvFull_1_8_1_ir_w1_1 ++ lg00AdvFull_1_8_1_ir_w1_2 ++
      lg00AdvFull_1_8_1_ir_w1_3 ++ lg00AdvFull_1_8_1_ir_w1_4 ++ lg00AdvFull_1_8_1_ir_w1_5 ++
      lg00AdvFull_1_8_1_ir_w1_6 ++ lg00AdvFull_1_8_1_ir_w1_7 ++ lg00AdvFull_1_8_1_ir_w1_8),
      (lg00AdvFull_1_8_1_ir_w2_0 ++ lg00AdvFull_1_8_1_ir_w2_1 ++ lg00AdvFull_1_8_1_ir_w2_2 ++
      lg00AdvFull_1_8_1_ir_w2_3 ++ lg00AdvFull_1_8_1_ir_w2_4 ++ lg00AdvFull_1_8_1_ir_w2_5 ++
      lg00AdvFull_1_8_1_ir_w2_6 ++ lg00AdvFull_1_8_1_ir_w2_7 ++ lg00AdvFull_1_8_1_ir_w2_8)]

noncomputable def lg00AdvFull_0_4482_rr : PackedAdvice where
  la := ⟨[-26, -32], [53, 65], [141, 1], 251, 32⟩
  lb := ⟨[-25, -38], [51, 77], [141, 1], 251, 32⟩
  target := ⟨[-30, -42], [61, 85], [141, 1], 251, 32⟩
  scale := 134
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_4482_rr_w0_0 ++ lg00AdvFull_0_4482_rr_w0_1 ++ lg00AdvFull_0_4482_rr_w0_2 ++
      lg00AdvFull_0_4482_rr_w0_3 ++ lg00AdvFull_0_4482_rr_w0_4 ++ lg00AdvFull_0_4482_rr_w0_5 ++
      lg00AdvFull_0_4482_rr_w0_6 ++ lg00AdvFull_0_4482_rr_w0_7 ++ lg00AdvFull_0_4482_rr_w0_8 ++
      lg00AdvFull_0_4482_rr_w0_9 ++ lg00AdvFull_0_4482_rr_w0_10), (lg00AdvFull_0_4482_rr_w1_0 ++
      lg00AdvFull_0_4482_rr_w1_1 ++ lg00AdvFull_0_4482_rr_w1_2 ++ lg00AdvFull_0_4482_rr_w1_3 ++
      lg00AdvFull_0_4482_rr_w1_4 ++ lg00AdvFull_0_4482_rr_w1_5 ++ lg00AdvFull_0_4482_rr_w1_6 ++
      lg00AdvFull_0_4482_rr_w1_7 ++ lg00AdvFull_0_4482_rr_w1_8 ++ lg00AdvFull_0_4482_rr_w1_9 ++
      lg00AdvFull_0_4482_rr_w1_10), (lg00AdvFull_0_4482_rr_w2_0 ++ lg00AdvFull_0_4482_rr_w2_1 ++
      lg00AdvFull_0_4482_rr_w2_2 ++ lg00AdvFull_0_4482_rr_w2_3 ++ lg00AdvFull_0_4482_rr_w2_4 ++
      lg00AdvFull_0_4482_rr_w2_5 ++ lg00AdvFull_0_4482_rr_w2_6 ++ lg00AdvFull_0_4482_rr_w2_7 ++
      lg00AdvFull_0_4482_rr_w2_8 ++ lg00AdvFull_0_4482_rr_w2_9 ++ lg00AdvFull_0_4482_rr_w2_10)]

noncomputable def lg00AdvFull_0_4483_ri : PackedAdvice where
  la := ⟨[-26, -32], [53, 65], [141, 1], 251, 32⟩
  lb := ⟨[-25, -38], [51, 77], [141, 1], 251, 32⟩
  target := ⟨[-30, -42], [61, 85], [141, 1], 251, 32⟩
  scale := 134
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_4483_ri_w0_0 ++ lg00AdvFull_0_4483_ri_w0_1 ++ lg00AdvFull_0_4483_ri_w0_2 ++
      lg00AdvFull_0_4483_ri_w0_3 ++ lg00AdvFull_0_4483_ri_w0_4 ++ lg00AdvFull_0_4483_ri_w0_5 ++
      lg00AdvFull_0_4483_ri_w0_6 ++ lg00AdvFull_0_4483_ri_w0_7 ++ lg00AdvFull_0_4483_ri_w0_8 ++
      lg00AdvFull_0_4483_ri_w0_9 ++ lg00AdvFull_0_4483_ri_w0_10), (lg00AdvFull_0_4483_ri_w1_0 ++
      lg00AdvFull_0_4483_ri_w1_1 ++ lg00AdvFull_0_4483_ri_w1_2 ++ lg00AdvFull_0_4483_ri_w1_3 ++
      lg00AdvFull_0_4483_ri_w1_4 ++ lg00AdvFull_0_4483_ri_w1_5 ++ lg00AdvFull_0_4483_ri_w1_6 ++
      lg00AdvFull_0_4483_ri_w1_7 ++ lg00AdvFull_0_4483_ri_w1_8 ++ lg00AdvFull_0_4483_ri_w1_9 ++
      lg00AdvFull_0_4483_ri_w1_10), (lg00AdvFull_0_4483_ri_w2_0 ++ lg00AdvFull_0_4483_ri_w2_1 ++
      lg00AdvFull_0_4483_ri_w2_2 ++ lg00AdvFull_0_4483_ri_w2_3 ++ lg00AdvFull_0_4483_ri_w2_4 ++
      lg00AdvFull_0_4483_ri_w2_5 ++ lg00AdvFull_0_4483_ri_w2_6 ++ lg00AdvFull_0_4483_ri_w2_7 ++
      lg00AdvFull_0_4483_ri_w2_8 ++ lg00AdvFull_0_4483_ri_w2_9 ++ lg00AdvFull_0_4483_ri_w2_10)]

noncomputable def lg00AdvFull_0_4484_ri : PackedAdvice where
  la := ⟨[-26, -32], [53, 65], [141, 1], 251, 32⟩
  lb := ⟨[-25, -38], [51, 77], [141, 1], 251, 32⟩
  target := ⟨[-31, -43], [63, 87], [141, 1], 251, 32⟩
  scale := 134
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_4484_ri_w0_0 ++ lg00AdvFull_0_4484_ri_w0_1 ++ lg00AdvFull_0_4484_ri_w0_2 ++
      lg00AdvFull_0_4484_ri_w0_3 ++ lg00AdvFull_0_4484_ri_w0_4 ++ lg00AdvFull_0_4484_ri_w0_5 ++
      lg00AdvFull_0_4484_ri_w0_6 ++ lg00AdvFull_0_4484_ri_w0_7 ++ lg00AdvFull_0_4484_ri_w0_8 ++
      lg00AdvFull_0_4484_ri_w0_9 ++ lg00AdvFull_0_4484_ri_w0_10), (lg00AdvFull_0_4484_ri_w1_0 ++
      lg00AdvFull_0_4484_ri_w1_1 ++ lg00AdvFull_0_4484_ri_w1_2 ++ lg00AdvFull_0_4484_ri_w1_3 ++
      lg00AdvFull_0_4484_ri_w1_4 ++ lg00AdvFull_0_4484_ri_w1_5 ++ lg00AdvFull_0_4484_ri_w1_6 ++
      lg00AdvFull_0_4484_ri_w1_7 ++ lg00AdvFull_0_4484_ri_w1_8 ++ lg00AdvFull_0_4484_ri_w1_9 ++
      lg00AdvFull_0_4484_ri_w1_10), (lg00AdvFull_0_4484_ri_w2_0 ++ lg00AdvFull_0_4484_ri_w2_1 ++
      lg00AdvFull_0_4484_ri_w2_2 ++ lg00AdvFull_0_4484_ri_w2_3 ++ lg00AdvFull_0_4484_ri_w2_4 ++
      lg00AdvFull_0_4484_ri_w2_5 ++ lg00AdvFull_0_4484_ri_w2_6 ++ lg00AdvFull_0_4484_ri_w2_7 ++
      lg00AdvFull_0_4484_ri_w2_8 ++ lg00AdvFull_0_4484_ri_w2_9 ++ lg00AdvFull_0_4484_ri_w2_10)]

noncomputable def lg00AdvFull_0_4485_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [127, 1], 255, 32⟩
  lb := ⟨[-25, -38], [51, 77], [127, 1], 255, 32⟩
  target := ⟨[-31, -43], [63, 87], [127, 1], 255, 32⟩
  scale := 134
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_4485_rr_w0_0 ++ lg00AdvFull_0_4485_rr_w0_1 ++ lg00AdvFull_0_4485_rr_w0_2 ++
      lg00AdvFull_0_4485_rr_w0_3 ++ lg00AdvFull_0_4485_rr_w0_4 ++ lg00AdvFull_0_4485_rr_w0_5 ++
      lg00AdvFull_0_4485_rr_w0_6 ++ lg00AdvFull_0_4485_rr_w0_7 ++ lg00AdvFull_0_4485_rr_w0_8 ++
      lg00AdvFull_0_4485_rr_w0_9), (lg00AdvFull_0_4485_rr_w1_0 ++ lg00AdvFull_0_4485_rr_w1_1 ++
      lg00AdvFull_0_4485_rr_w1_2 ++ lg00AdvFull_0_4485_rr_w1_3 ++ lg00AdvFull_0_4485_rr_w1_4 ++
      lg00AdvFull_0_4485_rr_w1_5 ++ lg00AdvFull_0_4485_rr_w1_6 ++ lg00AdvFull_0_4485_rr_w1_7 ++
      lg00AdvFull_0_4485_rr_w1_8 ++ lg00AdvFull_0_4485_rr_w1_9), (lg00AdvFull_0_4485_rr_w2_0 ++
      lg00AdvFull_0_4485_rr_w2_1 ++ lg00AdvFull_0_4485_rr_w2_2 ++ lg00AdvFull_0_4485_rr_w2_3 ++
      lg00AdvFull_0_4485_rr_w2_4 ++ lg00AdvFull_0_4485_rr_w2_5 ++ lg00AdvFull_0_4485_rr_w2_6 ++
      lg00AdvFull_0_4485_rr_w2_7 ++ lg00AdvFull_0_4485_rr_w2_8 ++ lg00AdvFull_0_4485_rr_w2_9)]

noncomputable def lg00AdvFull_1_15_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 266, 32⟩
  lb := ⟨[-22, -29], [46, 58], [108, 1], 266, 32⟩
  target := ⟨[-35, -46], [72, 91], [108, 1], 266, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_15_0_ir_w0_0 ++ lg00AdvFull_1_15_0_ir_w0_1 ++ lg00AdvFull_1_15_0_ir_w0_2 ++
      lg00AdvFull_1_15_0_ir_w0_3 ++ lg00AdvFull_1_15_0_ir_w0_4 ++ lg00AdvFull_1_15_0_ir_w0_5 ++
      lg00AdvFull_1_15_0_ir_w0_6 ++ lg00AdvFull_1_15_0_ir_w0_7), (lg00AdvFull_1_15_0_ir_w1_0 ++
      lg00AdvFull_1_15_0_ir_w1_1 ++ lg00AdvFull_1_15_0_ir_w1_2 ++ lg00AdvFull_1_15_0_ir_w1_3 ++
      lg00AdvFull_1_15_0_ir_w1_4 ++ lg00AdvFull_1_15_0_ir_w1_5 ++ lg00AdvFull_1_15_0_ir_w1_6 ++
      lg00AdvFull_1_15_0_ir_w1_7), (lg00AdvFull_1_15_0_ir_w2_0 ++ lg00AdvFull_1_15_0_ir_w2_1 ++
      lg00AdvFull_1_15_0_ir_w2_2 ++ lg00AdvFull_1_15_0_ir_w2_3 ++ lg00AdvFull_1_15_0_ir_w2_4 ++
      lg00AdvFull_1_15_0_ir_w2_5 ++ lg00AdvFull_1_15_0_ir_w2_6 ++ lg00AdvFull_1_15_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_15_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 266, 32⟩
  lb := ⟨[-22, -29], [46, 58], [108, 1], 266, 32⟩
  target := ⟨[-35, -47], [72, 93], [108, 1], 266, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_15_1_ir_w0_0 ++ lg00AdvFull_1_15_1_ir_w0_1 ++ lg00AdvFull_1_15_1_ir_w0_2 ++
      lg00AdvFull_1_15_1_ir_w0_3 ++ lg00AdvFull_1_15_1_ir_w0_4 ++ lg00AdvFull_1_15_1_ir_w0_5 ++
      lg00AdvFull_1_15_1_ir_w0_6 ++ lg00AdvFull_1_15_1_ir_w0_7), (lg00AdvFull_1_15_1_ir_w1_0 ++
      lg00AdvFull_1_15_1_ir_w1_1 ++ lg00AdvFull_1_15_1_ir_w1_2 ++ lg00AdvFull_1_15_1_ir_w1_3 ++
      lg00AdvFull_1_15_1_ir_w1_4 ++ lg00AdvFull_1_15_1_ir_w1_5 ++ lg00AdvFull_1_15_1_ir_w1_6 ++
      lg00AdvFull_1_15_1_ir_w1_7), (lg00AdvFull_1_15_1_ir_w2_0 ++ lg00AdvFull_1_15_1_ir_w2_1 ++
      lg00AdvFull_1_15_1_ir_w2_2 ++ lg00AdvFull_1_15_1_ir_w2_3 ++ lg00AdvFull_1_15_1_ir_w2_4 ++
      lg00AdvFull_1_15_1_ir_w2_5 ++ lg00AdvFull_1_15_1_ir_w2_6 ++ lg00AdvFull_1_15_1_ir_w2_7)]

noncomputable def lg00AdvFull_1_16_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 267, 32⟩
  lb := ⟨[-23, -27], [46, 58], [108, 1], 267, 32⟩
  target := ⟨[-36, -44], [71, 92], [108, 1], 267, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_16_0_ir_w0_0 ++ lg00AdvFull_1_16_0_ir_w0_1 ++ lg00AdvFull_1_16_0_ir_w0_2 ++
      lg00AdvFull_1_16_0_ir_w0_3 ++ lg00AdvFull_1_16_0_ir_w0_4 ++ lg00AdvFull_1_16_0_ir_w0_5 ++
      lg00AdvFull_1_16_0_ir_w0_6 ++ lg00AdvFull_1_16_0_ir_w0_7), (lg00AdvFull_1_16_0_ir_w1_0 ++
      lg00AdvFull_1_16_0_ir_w1_1 ++ lg00AdvFull_1_16_0_ir_w1_2 ++ lg00AdvFull_1_16_0_ir_w1_3 ++
      lg00AdvFull_1_16_0_ir_w1_4 ++ lg00AdvFull_1_16_0_ir_w1_5 ++ lg00AdvFull_1_16_0_ir_w1_6 ++
      lg00AdvFull_1_16_0_ir_w1_7), (lg00AdvFull_1_16_0_ir_w2_0 ++ lg00AdvFull_1_16_0_ir_w2_1 ++
      lg00AdvFull_1_16_0_ir_w2_2 ++ lg00AdvFull_1_16_0_ir_w2_3 ++ lg00AdvFull_1_16_0_ir_w2_4 ++
      lg00AdvFull_1_16_0_ir_w2_5 ++ lg00AdvFull_1_16_0_ir_w2_6 ++ lg00AdvFull_1_16_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_16_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 267, 32⟩
  lb := ⟨[-23, -27], [46, 58], [108, 1], 267, 32⟩
  target := ⟨[-36, -45], [71, 93], [108, 1], 267, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_16_1_ir_w0_0 ++ lg00AdvFull_1_16_1_ir_w0_1 ++ lg00AdvFull_1_16_1_ir_w0_2 ++
      lg00AdvFull_1_16_1_ir_w0_3 ++ lg00AdvFull_1_16_1_ir_w0_4 ++ lg00AdvFull_1_16_1_ir_w0_5 ++
      lg00AdvFull_1_16_1_ir_w0_6 ++ lg00AdvFull_1_16_1_ir_w0_7), (lg00AdvFull_1_16_1_ir_w1_0 ++
      lg00AdvFull_1_16_1_ir_w1_1 ++ lg00AdvFull_1_16_1_ir_w1_2 ++ lg00AdvFull_1_16_1_ir_w1_3 ++
      lg00AdvFull_1_16_1_ir_w1_4 ++ lg00AdvFull_1_16_1_ir_w1_5 ++ lg00AdvFull_1_16_1_ir_w1_6 ++
      lg00AdvFull_1_16_1_ir_w1_7), (lg00AdvFull_1_16_1_ir_w2_0 ++ lg00AdvFull_1_16_1_ir_w2_1 ++
      lg00AdvFull_1_16_1_ir_w2_2 ++ lg00AdvFull_1_16_1_ir_w2_3 ++ lg00AdvFull_1_16_1_ir_w2_4 ++
      lg00AdvFull_1_16_1_ir_w2_5 ++ lg00AdvFull_1_16_1_ir_w2_6 ++ lg00AdvFull_1_16_1_ir_w2_7)]

noncomputable def lg00AdvFull_0_5089_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 250, 32⟩
  lb := ⟨[-25, -31], [51, 63], [113, 1], 250, 32⟩
  target := ⟨[-29, -36], [59, 73], [113, 1], 250, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_5089_rr_w0_0 ++ lg00AdvFull_0_5089_rr_w0_1 ++ lg00AdvFull_0_5089_rr_w0_2 ++
      lg00AdvFull_0_5089_rr_w0_3 ++ lg00AdvFull_0_5089_rr_w0_4 ++ lg00AdvFull_0_5089_rr_w0_5 ++
      lg00AdvFull_0_5089_rr_w0_6 ++ lg00AdvFull_0_5089_rr_w0_7 ++ lg00AdvFull_0_5089_rr_w0_8),
      (lg00AdvFull_0_5089_rr_w1_0 ++ lg00AdvFull_0_5089_rr_w1_1 ++ lg00AdvFull_0_5089_rr_w1_2 ++
      lg00AdvFull_0_5089_rr_w1_3 ++ lg00AdvFull_0_5089_rr_w1_4 ++ lg00AdvFull_0_5089_rr_w1_5 ++
      lg00AdvFull_0_5089_rr_w1_6 ++ lg00AdvFull_0_5089_rr_w1_7 ++ lg00AdvFull_0_5089_rr_w1_8),
      (lg00AdvFull_0_5089_rr_w2_0 ++ lg00AdvFull_0_5089_rr_w2_1 ++ lg00AdvFull_0_5089_rr_w2_2 ++
      lg00AdvFull_0_5089_rr_w2_3 ++ lg00AdvFull_0_5089_rr_w2_4 ++ lg00AdvFull_0_5089_rr_w2_5 ++
      lg00AdvFull_0_5089_rr_w2_6 ++ lg00AdvFull_0_5089_rr_w2_7 ++ lg00AdvFull_0_5089_rr_w2_8)]

noncomputable def lg00AdvFull_0_5090_ri : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 250, 32⟩
  lb := ⟨[-25, -31], [51, 63], [113, 1], 250, 32⟩
  target := ⟨[-29, -36], [59, 73], [113, 1], 250, 32⟩
  scale := 135
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_5090_ri_w0_0 ++ lg00AdvFull_0_5090_ri_w0_1 ++ lg00AdvFull_0_5090_ri_w0_2 ++
      lg00AdvFull_0_5090_ri_w0_3 ++ lg00AdvFull_0_5090_ri_w0_4 ++ lg00AdvFull_0_5090_ri_w0_5 ++
      lg00AdvFull_0_5090_ri_w0_6 ++ lg00AdvFull_0_5090_ri_w0_7 ++ lg00AdvFull_0_5090_ri_w0_8),
      (lg00AdvFull_0_5090_ri_w1_0 ++ lg00AdvFull_0_5090_ri_w1_1 ++ lg00AdvFull_0_5090_ri_w1_2 ++
      lg00AdvFull_0_5090_ri_w1_3 ++ lg00AdvFull_0_5090_ri_w1_4 ++ lg00AdvFull_0_5090_ri_w1_5 ++
      lg00AdvFull_0_5090_ri_w1_6 ++ lg00AdvFull_0_5090_ri_w1_7 ++ lg00AdvFull_0_5090_ri_w1_8),
      (lg00AdvFull_0_5090_ri_w2_0 ++ lg00AdvFull_0_5090_ri_w2_1 ++ lg00AdvFull_0_5090_ri_w2_2 ++
      lg00AdvFull_0_5090_ri_w2_3 ++ lg00AdvFull_0_5090_ri_w2_4 ++ lg00AdvFull_0_5090_ri_w2_5 ++
      lg00AdvFull_0_5090_ri_w2_6 ++ lg00AdvFull_0_5090_ri_w2_7 ++ lg00AdvFull_0_5090_ri_w2_8)]

noncomputable def lg00AdvFull_0_5091_ri : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 250, 32⟩
  lb := ⟨[-25, -31], [51, 63], [113, 1], 250, 32⟩
  target := ⟨[-29, -36], [59, 73], [113, 1], 250, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_5091_ri_w0_0 ++ lg00AdvFull_0_5091_ri_w0_1 ++ lg00AdvFull_0_5091_ri_w0_2 ++
      lg00AdvFull_0_5091_ri_w0_3 ++ lg00AdvFull_0_5091_ri_w0_4 ++ lg00AdvFull_0_5091_ri_w0_5 ++
      lg00AdvFull_0_5091_ri_w0_6 ++ lg00AdvFull_0_5091_ri_w0_7 ++ lg00AdvFull_0_5091_ri_w0_8),
      (lg00AdvFull_0_5091_ri_w1_0 ++ lg00AdvFull_0_5091_ri_w1_1 ++ lg00AdvFull_0_5091_ri_w1_2 ++
      lg00AdvFull_0_5091_ri_w1_3 ++ lg00AdvFull_0_5091_ri_w1_4 ++ lg00AdvFull_0_5091_ri_w1_5 ++
      lg00AdvFull_0_5091_ri_w1_6 ++ lg00AdvFull_0_5091_ri_w1_7 ++ lg00AdvFull_0_5091_ri_w1_8),
      (lg00AdvFull_0_5091_ri_w2_0 ++ lg00AdvFull_0_5091_ri_w2_1 ++ lg00AdvFull_0_5091_ri_w2_2 ++
      lg00AdvFull_0_5091_ri_w2_3 ++ lg00AdvFull_0_5091_ri_w2_4 ++ lg00AdvFull_0_5091_ri_w2_5 ++
      lg00AdvFull_0_5091_ri_w2_6 ++ lg00AdvFull_0_5091_ri_w2_7 ++ lg00AdvFull_0_5091_ri_w2_8)]

noncomputable def lg00AdvFull_0_5150_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 251, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 251, 32⟩
  target := ⟨[-26, -31], [53, 63], [101, 1], 251, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_5150_rr_w0_0 ++ lg00AdvFull_0_5150_rr_w0_1 ++ lg00AdvFull_0_5150_rr_w0_2 ++
      lg00AdvFull_0_5150_rr_w0_3 ++ lg00AdvFull_0_5150_rr_w0_4 ++ lg00AdvFull_0_5150_rr_w0_5 ++
      lg00AdvFull_0_5150_rr_w0_6 ++ lg00AdvFull_0_5150_rr_w0_7), (lg00AdvFull_0_5150_rr_w1_0 ++
      lg00AdvFull_0_5150_rr_w1_1 ++ lg00AdvFull_0_5150_rr_w1_2 ++ lg00AdvFull_0_5150_rr_w1_3 ++
      lg00AdvFull_0_5150_rr_w1_4 ++ lg00AdvFull_0_5150_rr_w1_5 ++ lg00AdvFull_0_5150_rr_w1_6 ++
      lg00AdvFull_0_5150_rr_w1_7), (lg00AdvFull_0_5150_rr_w2_0 ++ lg00AdvFull_0_5150_rr_w2_1 ++
      lg00AdvFull_0_5150_rr_w2_2 ++ lg00AdvFull_0_5150_rr_w2_3 ++ lg00AdvFull_0_5150_rr_w2_4 ++
      lg00AdvFull_0_5150_rr_w2_5 ++ lg00AdvFull_0_5150_rr_w2_6 ++ lg00AdvFull_0_5150_rr_w2_7)]

noncomputable def lg00AdvFull_1_14_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-22, -31], [48, 60], [110, 1], 268, 32⟩
  target := ⟨[-35, -49], [74, 96], [110, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_14_0_ir_w0_0 ++ lg00AdvFull_1_14_0_ir_w0_1 ++ lg00AdvFull_1_14_0_ir_w0_2 ++
      lg00AdvFull_1_14_0_ir_w0_3 ++ lg00AdvFull_1_14_0_ir_w0_4 ++ lg00AdvFull_1_14_0_ir_w0_5 ++
      lg00AdvFull_1_14_0_ir_w0_6 ++ lg00AdvFull_1_14_0_ir_w0_7), (lg00AdvFull_1_14_0_ir_w1_0 ++
      lg00AdvFull_1_14_0_ir_w1_1 ++ lg00AdvFull_1_14_0_ir_w1_2 ++ lg00AdvFull_1_14_0_ir_w1_3 ++
      lg00AdvFull_1_14_0_ir_w1_4 ++ lg00AdvFull_1_14_0_ir_w1_5 ++ lg00AdvFull_1_14_0_ir_w1_6 ++
      lg00AdvFull_1_14_0_ir_w1_7), (lg00AdvFull_1_14_0_ir_w2_0 ++ lg00AdvFull_1_14_0_ir_w2_1 ++
      lg00AdvFull_1_14_0_ir_w2_2 ++ lg00AdvFull_1_14_0_ir_w2_3 ++ lg00AdvFull_1_14_0_ir_w2_4 ++
      lg00AdvFull_1_14_0_ir_w2_5 ++ lg00AdvFull_1_14_0_ir_w2_6 ++ lg00AdvFull_1_14_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_14_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-22, -31], [48, 60], [110, 1], 268, 32⟩
  target := ⟨[-35, -49], [74, 96], [110, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_14_1_ir_w0_0 ++ lg00AdvFull_1_14_1_ir_w0_1 ++ lg00AdvFull_1_14_1_ir_w0_2 ++
      lg00AdvFull_1_14_1_ir_w0_3 ++ lg00AdvFull_1_14_1_ir_w0_4 ++ lg00AdvFull_1_14_1_ir_w0_5 ++
      lg00AdvFull_1_14_1_ir_w0_6 ++ lg00AdvFull_1_14_1_ir_w0_7), (lg00AdvFull_1_14_1_ir_w1_0 ++
      lg00AdvFull_1_14_1_ir_w1_1 ++ lg00AdvFull_1_14_1_ir_w1_2 ++ lg00AdvFull_1_14_1_ir_w1_3 ++
      lg00AdvFull_1_14_1_ir_w1_4 ++ lg00AdvFull_1_14_1_ir_w1_5 ++ lg00AdvFull_1_14_1_ir_w1_6 ++
      lg00AdvFull_1_14_1_ir_w1_7), (lg00AdvFull_1_14_1_ir_w2_0 ++ lg00AdvFull_1_14_1_ir_w2_1 ++
      lg00AdvFull_1_14_1_ir_w2_2 ++ lg00AdvFull_1_14_1_ir_w2_3 ++ lg00AdvFull_1_14_1_ir_w2_4 ++
      lg00AdvFull_1_14_1_ir_w2_5 ++ lg00AdvFull_1_14_1_ir_w2_6 ++ lg00AdvFull_1_14_1_ir_w2_7)]

noncomputable def lg00AdvFull_1_17_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [112, 1], 269, 32⟩
  lb := ⟨[-25, -29], [49, 62], [112, 1], 269, 32⟩
  target := ⟨[-39, -44], [76, 95], [112, 1], 269, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_17_0_ir_w0_0 ++ lg00AdvFull_1_17_0_ir_w0_1 ++ lg00AdvFull_1_17_0_ir_w0_2 ++
      lg00AdvFull_1_17_0_ir_w0_3 ++ lg00AdvFull_1_17_0_ir_w0_4 ++ lg00AdvFull_1_17_0_ir_w0_5 ++
      lg00AdvFull_1_17_0_ir_w0_6 ++ lg00AdvFull_1_17_0_ir_w0_7), (lg00AdvFull_1_17_0_ir_w1_0 ++
      lg00AdvFull_1_17_0_ir_w1_1 ++ lg00AdvFull_1_17_0_ir_w1_2 ++ lg00AdvFull_1_17_0_ir_w1_3 ++
      lg00AdvFull_1_17_0_ir_w1_4 ++ lg00AdvFull_1_17_0_ir_w1_5 ++ lg00AdvFull_1_17_0_ir_w1_6 ++
      lg00AdvFull_1_17_0_ir_w1_7), (lg00AdvFull_1_17_0_ir_w2_0 ++ lg00AdvFull_1_17_0_ir_w2_1 ++
      lg00AdvFull_1_17_0_ir_w2_2 ++ lg00AdvFull_1_17_0_ir_w2_3 ++ lg00AdvFull_1_17_0_ir_w2_4 ++
      lg00AdvFull_1_17_0_ir_w2_5 ++ lg00AdvFull_1_17_0_ir_w2_6 ++ lg00AdvFull_1_17_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_17_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [112, 1], 269, 32⟩
  lb := ⟨[-25, -29], [49, 62], [112, 1], 269, 32⟩
  target := ⟨[-39, -45], [76, 96], [112, 1], 269, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_17_1_ir_w0_0 ++ lg00AdvFull_1_17_1_ir_w0_1 ++ lg00AdvFull_1_17_1_ir_w0_2 ++
      lg00AdvFull_1_17_1_ir_w0_3 ++ lg00AdvFull_1_17_1_ir_w0_4 ++ lg00AdvFull_1_17_1_ir_w0_5 ++
      lg00AdvFull_1_17_1_ir_w0_6 ++ lg00AdvFull_1_17_1_ir_w0_7), (lg00AdvFull_1_17_1_ir_w1_0 ++
      lg00AdvFull_1_17_1_ir_w1_1 ++ lg00AdvFull_1_17_1_ir_w1_2 ++ lg00AdvFull_1_17_1_ir_w1_3 ++
      lg00AdvFull_1_17_1_ir_w1_4 ++ lg00AdvFull_1_17_1_ir_w1_5 ++ lg00AdvFull_1_17_1_ir_w1_6 ++
      lg00AdvFull_1_17_1_ir_w1_7), (lg00AdvFull_1_17_1_ir_w2_0 ++ lg00AdvFull_1_17_1_ir_w2_1 ++
      lg00AdvFull_1_17_1_ir_w2_2 ++ lg00AdvFull_1_17_1_ir_w2_3 ++ lg00AdvFull_1_17_1_ir_w2_4 ++
      lg00AdvFull_1_17_1_ir_w2_5 ++ lg00AdvFull_1_17_1_ir_w2_6 ++ lg00AdvFull_1_17_1_ir_w2_7)]

noncomputable def lg00AdvFull_0_6228_rr : PackedAdvice where
  la := ⟨[-26, -30], [53, 61], [131, 1], 248, 32⟩
  lb := ⟨[-27, -35], [55, 71], [131, 1], 248, 32⟩
  target := ⟨[-31, -41], [63, 83], [131, 1], 248, 32⟩
  scale := 134
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_6228_rr_w0_0 ++ lg00AdvFull_0_6228_rr_w0_1 ++ lg00AdvFull_0_6228_rr_w0_2 ++
      lg00AdvFull_0_6228_rr_w0_3 ++ lg00AdvFull_0_6228_rr_w0_4 ++ lg00AdvFull_0_6228_rr_w0_5 ++
      lg00AdvFull_0_6228_rr_w0_6 ++ lg00AdvFull_0_6228_rr_w0_7 ++ lg00AdvFull_0_6228_rr_w0_8 ++
      lg00AdvFull_0_6228_rr_w0_9), (lg00AdvFull_0_6228_rr_w1_0 ++ lg00AdvFull_0_6228_rr_w1_1 ++
      lg00AdvFull_0_6228_rr_w1_2 ++ lg00AdvFull_0_6228_rr_w1_3 ++ lg00AdvFull_0_6228_rr_w1_4 ++
      lg00AdvFull_0_6228_rr_w1_5 ++ lg00AdvFull_0_6228_rr_w1_6 ++ lg00AdvFull_0_6228_rr_w1_7 ++
      lg00AdvFull_0_6228_rr_w1_8 ++ lg00AdvFull_0_6228_rr_w1_9), (lg00AdvFull_0_6228_rr_w2_0 ++
      lg00AdvFull_0_6228_rr_w2_1 ++ lg00AdvFull_0_6228_rr_w2_2 ++ lg00AdvFull_0_6228_rr_w2_3 ++
      lg00AdvFull_0_6228_rr_w2_4 ++ lg00AdvFull_0_6228_rr_w2_5 ++ lg00AdvFull_0_6228_rr_w2_6 ++
      lg00AdvFull_0_6228_rr_w2_7 ++ lg00AdvFull_0_6228_rr_w2_8 ++ lg00AdvFull_0_6228_rr_w2_9)]

noncomputable def lg00AdvFull_0_6229_ri : PackedAdvice where
  la := ⟨[-26, -30], [53, 61], [131, 1], 248, 32⟩
  lb := ⟨[-27, -35], [55, 71], [131, 1], 248, 32⟩
  target := ⟨[-32, -41], [65, 83], [131, 1], 248, 32⟩
  scale := 134
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_6229_ri_w0_0 ++ lg00AdvFull_0_6229_ri_w0_1 ++ lg00AdvFull_0_6229_ri_w0_2 ++
      lg00AdvFull_0_6229_ri_w0_3 ++ lg00AdvFull_0_6229_ri_w0_4 ++ lg00AdvFull_0_6229_ri_w0_5 ++
      lg00AdvFull_0_6229_ri_w0_6 ++ lg00AdvFull_0_6229_ri_w0_7 ++ lg00AdvFull_0_6229_ri_w0_8 ++
      lg00AdvFull_0_6229_ri_w0_9), (lg00AdvFull_0_6229_ri_w1_0 ++ lg00AdvFull_0_6229_ri_w1_1 ++
      lg00AdvFull_0_6229_ri_w1_2 ++ lg00AdvFull_0_6229_ri_w1_3 ++ lg00AdvFull_0_6229_ri_w1_4 ++
      lg00AdvFull_0_6229_ri_w1_5 ++ lg00AdvFull_0_6229_ri_w1_6 ++ lg00AdvFull_0_6229_ri_w1_7 ++
      lg00AdvFull_0_6229_ri_w1_8 ++ lg00AdvFull_0_6229_ri_w1_9), (lg00AdvFull_0_6229_ri_w2_0 ++
      lg00AdvFull_0_6229_ri_w2_1 ++ lg00AdvFull_0_6229_ri_w2_2 ++ lg00AdvFull_0_6229_ri_w2_3 ++
      lg00AdvFull_0_6229_ri_w2_4 ++ lg00AdvFull_0_6229_ri_w2_5 ++ lg00AdvFull_0_6229_ri_w2_6 ++
      lg00AdvFull_0_6229_ri_w2_7 ++ lg00AdvFull_0_6229_ri_w2_8 ++ lg00AdvFull_0_6229_ri_w2_9)]

noncomputable def lg00AdvFull_0_6230_ri : PackedAdvice where
  la := ⟨[-26, -30], [53, 61], [131, 1], 249, 32⟩
  lb := ⟨[-27, -35], [55, 71], [131, 1], 249, 32⟩
  target := ⟨[-32, -42], [65, 85], [131, 1], 249, 32⟩
  scale := 134
  outLog := 128
  rounded :=
    [(lg00AdvFull_0_6230_ri_w0_0 ++ lg00AdvFull_0_6230_ri_w0_1 ++ lg00AdvFull_0_6230_ri_w0_2 ++
      lg00AdvFull_0_6230_ri_w0_3 ++ lg00AdvFull_0_6230_ri_w0_4 ++ lg00AdvFull_0_6230_ri_w0_5 ++
      lg00AdvFull_0_6230_ri_w0_6 ++ lg00AdvFull_0_6230_ri_w0_7 ++ lg00AdvFull_0_6230_ri_w0_8 ++
      lg00AdvFull_0_6230_ri_w0_9), (lg00AdvFull_0_6230_ri_w1_0 ++ lg00AdvFull_0_6230_ri_w1_1 ++
      lg00AdvFull_0_6230_ri_w1_2 ++ lg00AdvFull_0_6230_ri_w1_3 ++ lg00AdvFull_0_6230_ri_w1_4 ++
      lg00AdvFull_0_6230_ri_w1_5 ++ lg00AdvFull_0_6230_ri_w1_6 ++ lg00AdvFull_0_6230_ri_w1_7 ++
      lg00AdvFull_0_6230_ri_w1_8 ++ lg00AdvFull_0_6230_ri_w1_9), (lg00AdvFull_0_6230_ri_w2_0 ++
      lg00AdvFull_0_6230_ri_w2_1 ++ lg00AdvFull_0_6230_ri_w2_2 ++ lg00AdvFull_0_6230_ri_w2_3 ++
      lg00AdvFull_0_6230_ri_w2_4 ++ lg00AdvFull_0_6230_ri_w2_5 ++ lg00AdvFull_0_6230_ri_w2_6 ++
      lg00AdvFull_0_6230_ri_w2_7 ++ lg00AdvFull_0_6230_ri_w2_8 ++ lg00AdvFull_0_6230_ri_w2_9)]

noncomputable def lg00AdvFull_0_6231_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [121, 1], 250, 32⟩
  lb := ⟨[-27, -35], [55, 71], [121, 1], 250, 32⟩
  target := ⟨[-32, -42], [64, 85], [121, 1], 250, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_6231_rr_w0_0 ++ lg00AdvFull_0_6231_rr_w0_1 ++ lg00AdvFull_0_6231_rr_w0_2 ++
      lg00AdvFull_0_6231_rr_w0_3 ++ lg00AdvFull_0_6231_rr_w0_4 ++ lg00AdvFull_0_6231_rr_w0_5 ++
      lg00AdvFull_0_6231_rr_w0_6 ++ lg00AdvFull_0_6231_rr_w0_7 ++ lg00AdvFull_0_6231_rr_w0_8),
      (lg00AdvFull_0_6231_rr_w1_0 ++ lg00AdvFull_0_6231_rr_w1_1 ++ lg00AdvFull_0_6231_rr_w1_2 ++
      lg00AdvFull_0_6231_rr_w1_3 ++ lg00AdvFull_0_6231_rr_w1_4 ++ lg00AdvFull_0_6231_rr_w1_5 ++
      lg00AdvFull_0_6231_rr_w1_6 ++ lg00AdvFull_0_6231_rr_w1_7 ++ lg00AdvFull_0_6231_rr_w1_8),
      (lg00AdvFull_0_6231_rr_w2_0 ++ lg00AdvFull_0_6231_rr_w2_1 ++ lg00AdvFull_0_6231_rr_w2_2 ++
      lg00AdvFull_0_6231_rr_w2_3 ++ lg00AdvFull_0_6231_rr_w2_4 ++ lg00AdvFull_0_6231_rr_w2_5 ++
      lg00AdvFull_0_6231_rr_w2_6 ++ lg00AdvFull_0_6231_rr_w2_7 ++ lg00AdvFull_0_6231_rr_w2_8)]

noncomputable def lg00AdvFull_0_6232_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [121, 1], 251, 32⟩
  lb := ⟨[-27, -35], [55, 71], [121, 1], 251, 32⟩
  target := ⟨[-32, -40], [64, 81], [121, 1], 251, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_6232_rr_w0_0 ++ lg00AdvFull_0_6232_rr_w0_1 ++ lg00AdvFull_0_6232_rr_w0_2 ++
      lg00AdvFull_0_6232_rr_w0_3 ++ lg00AdvFull_0_6232_rr_w0_4 ++ lg00AdvFull_0_6232_rr_w0_5 ++
      lg00AdvFull_0_6232_rr_w0_6 ++ lg00AdvFull_0_6232_rr_w0_7 ++ lg00AdvFull_0_6232_rr_w0_8),
      (lg00AdvFull_0_6232_rr_w1_0 ++ lg00AdvFull_0_6232_rr_w1_1 ++ lg00AdvFull_0_6232_rr_w1_2 ++
      lg00AdvFull_0_6232_rr_w1_3 ++ lg00AdvFull_0_6232_rr_w1_4 ++ lg00AdvFull_0_6232_rr_w1_5 ++
      lg00AdvFull_0_6232_rr_w1_6 ++ lg00AdvFull_0_6232_rr_w1_7 ++ lg00AdvFull_0_6232_rr_w1_8),
      (lg00AdvFull_0_6232_rr_w2_0 ++ lg00AdvFull_0_6232_rr_w2_1 ++ lg00AdvFull_0_6232_rr_w2_2 ++
      lg00AdvFull_0_6232_rr_w2_3 ++ lg00AdvFull_0_6232_rr_w2_4 ++ lg00AdvFull_0_6232_rr_w2_5 ++
      lg00AdvFull_0_6232_rr_w2_6 ++ lg00AdvFull_0_6232_rr_w2_7 ++ lg00AdvFull_0_6232_rr_w2_8)]

noncomputable def lg00AdvFull_0_6350_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 252, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 252, 32⟩
  target := ⟨[-26, -30], [53, 61], [101, 1], 252, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_6350_rr_w0_0 ++ lg00AdvFull_0_6350_rr_w0_1 ++ lg00AdvFull_0_6350_rr_w0_2 ++
      lg00AdvFull_0_6350_rr_w0_3 ++ lg00AdvFull_0_6350_rr_w0_4 ++ lg00AdvFull_0_6350_rr_w0_5 ++
      lg00AdvFull_0_6350_rr_w0_6 ++ lg00AdvFull_0_6350_rr_w0_7), (lg00AdvFull_0_6350_rr_w1_0 ++
      lg00AdvFull_0_6350_rr_w1_1 ++ lg00AdvFull_0_6350_rr_w1_2 ++ lg00AdvFull_0_6350_rr_w1_3 ++
      lg00AdvFull_0_6350_rr_w1_4 ++ lg00AdvFull_0_6350_rr_w1_5 ++ lg00AdvFull_0_6350_rr_w1_6 ++
      lg00AdvFull_0_6350_rr_w1_7), (lg00AdvFull_0_6350_rr_w2_0 ++ lg00AdvFull_0_6350_rr_w2_1 ++
      lg00AdvFull_0_6350_rr_w2_2 ++ lg00AdvFull_0_6350_rr_w2_3 ++ lg00AdvFull_0_6350_rr_w2_4 ++
      lg00AdvFull_0_6350_rr_w2_5 ++ lg00AdvFull_0_6350_rr_w2_6 ++ lg00AdvFull_0_6350_rr_w2_7)]

noncomputable def lg00AdvFull_1_21_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 266, 32⟩
  lb := ⟨[-22, -29], [46, 58], [108, 1], 266, 32⟩
  target := ⟨[-35, -46], [72, 92], [108, 1], 266, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_21_0_ir_w0_0 ++ lg00AdvFull_1_21_0_ir_w0_1 ++ lg00AdvFull_1_21_0_ir_w0_2 ++
      lg00AdvFull_1_21_0_ir_w0_3 ++ lg00AdvFull_1_21_0_ir_w0_4 ++ lg00AdvFull_1_21_0_ir_w0_5 ++
      lg00AdvFull_1_21_0_ir_w0_6 ++ lg00AdvFull_1_21_0_ir_w0_7), (lg00AdvFull_1_21_0_ir_w1_0 ++
      lg00AdvFull_1_21_0_ir_w1_1 ++ lg00AdvFull_1_21_0_ir_w1_2 ++ lg00AdvFull_1_21_0_ir_w1_3 ++
      lg00AdvFull_1_21_0_ir_w1_4 ++ lg00AdvFull_1_21_0_ir_w1_5 ++ lg00AdvFull_1_21_0_ir_w1_6 ++
      lg00AdvFull_1_21_0_ir_w1_7), (lg00AdvFull_1_21_0_ir_w2_0 ++ lg00AdvFull_1_21_0_ir_w2_1 ++
      lg00AdvFull_1_21_0_ir_w2_2 ++ lg00AdvFull_1_21_0_ir_w2_3 ++ lg00AdvFull_1_21_0_ir_w2_4 ++
      lg00AdvFull_1_21_0_ir_w2_5 ++ lg00AdvFull_1_21_0_ir_w2_6 ++ lg00AdvFull_1_21_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_21_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [108, 1], 265, 32⟩
  lb := ⟨[-22, -29], [46, 58], [108, 1], 265, 32⟩
  target := ⟨[-35, -46], [72, 92], [108, 1], 265, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_21_1_ir_w0_0 ++ lg00AdvFull_1_21_1_ir_w0_1 ++ lg00AdvFull_1_21_1_ir_w0_2 ++
      lg00AdvFull_1_21_1_ir_w0_3 ++ lg00AdvFull_1_21_1_ir_w0_4 ++ lg00AdvFull_1_21_1_ir_w0_5 ++
      lg00AdvFull_1_21_1_ir_w0_6 ++ lg00AdvFull_1_21_1_ir_w0_7), (lg00AdvFull_1_21_1_ir_w1_0 ++
      lg00AdvFull_1_21_1_ir_w1_1 ++ lg00AdvFull_1_21_1_ir_w1_2 ++ lg00AdvFull_1_21_1_ir_w1_3 ++
      lg00AdvFull_1_21_1_ir_w1_4 ++ lg00AdvFull_1_21_1_ir_w1_5 ++ lg00AdvFull_1_21_1_ir_w1_6 ++
      lg00AdvFull_1_21_1_ir_w1_7), (lg00AdvFull_1_21_1_ir_w2_0 ++ lg00AdvFull_1_21_1_ir_w2_1 ++
      lg00AdvFull_1_21_1_ir_w2_2 ++ lg00AdvFull_1_21_1_ir_w2_3 ++ lg00AdvFull_1_21_1_ir_w2_4 ++
      lg00AdvFull_1_21_1_ir_w2_5 ++ lg00AdvFull_1_21_1_ir_w2_6 ++ lg00AdvFull_1_21_1_ir_w2_7)]

noncomputable def lg00AdvFull_1_22_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [109, 1], 268, 32⟩
  lb := ⟨[-24, -28], [47, 59], [109, 1], 268, 32⟩
  target := ⟨[-37, -44], [73, 92], [109, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_22_0_ir_w0_0 ++ lg00AdvFull_1_22_0_ir_w0_1 ++ lg00AdvFull_1_22_0_ir_w0_2 ++
      lg00AdvFull_1_22_0_ir_w0_3 ++ lg00AdvFull_1_22_0_ir_w0_4 ++ lg00AdvFull_1_22_0_ir_w0_5 ++
      lg00AdvFull_1_22_0_ir_w0_6 ++ lg00AdvFull_1_22_0_ir_w0_7), (lg00AdvFull_1_22_0_ir_w1_0 ++
      lg00AdvFull_1_22_0_ir_w1_1 ++ lg00AdvFull_1_22_0_ir_w1_2 ++ lg00AdvFull_1_22_0_ir_w1_3 ++
      lg00AdvFull_1_22_0_ir_w1_4 ++ lg00AdvFull_1_22_0_ir_w1_5 ++ lg00AdvFull_1_22_0_ir_w1_6 ++
      lg00AdvFull_1_22_0_ir_w1_7), (lg00AdvFull_1_22_0_ir_w2_0 ++ lg00AdvFull_1_22_0_ir_w2_1 ++
      lg00AdvFull_1_22_0_ir_w2_2 ++ lg00AdvFull_1_22_0_ir_w2_3 ++ lg00AdvFull_1_22_0_ir_w2_4 ++
      lg00AdvFull_1_22_0_ir_w2_5 ++ lg00AdvFull_1_22_0_ir_w2_6 ++ lg00AdvFull_1_22_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_22_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [109, 1], 268, 32⟩
  lb := ⟨[-24, -28], [47, 59], [109, 1], 268, 32⟩
  target := ⟨[-37, -45], [73, 94], [109, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_22_1_ir_w0_0 ++ lg00AdvFull_1_22_1_ir_w0_1 ++ lg00AdvFull_1_22_1_ir_w0_2 ++
      lg00AdvFull_1_22_1_ir_w0_3 ++ lg00AdvFull_1_22_1_ir_w0_4 ++ lg00AdvFull_1_22_1_ir_w0_5 ++
      lg00AdvFull_1_22_1_ir_w0_6 ++ lg00AdvFull_1_22_1_ir_w0_7), (lg00AdvFull_1_22_1_ir_w1_0 ++
      lg00AdvFull_1_22_1_ir_w1_1 ++ lg00AdvFull_1_22_1_ir_w1_2 ++ lg00AdvFull_1_22_1_ir_w1_3 ++
      lg00AdvFull_1_22_1_ir_w1_4 ++ lg00AdvFull_1_22_1_ir_w1_5 ++ lg00AdvFull_1_22_1_ir_w1_6 ++
      lg00AdvFull_1_22_1_ir_w1_7), (lg00AdvFull_1_22_1_ir_w2_0 ++ lg00AdvFull_1_22_1_ir_w2_1 ++
      lg00AdvFull_1_22_1_ir_w2_2 ++ lg00AdvFull_1_22_1_ir_w2_3 ++ lg00AdvFull_1_22_1_ir_w2_4 ++
      lg00AdvFull_1_22_1_ir_w2_5 ++ lg00AdvFull_1_22_1_ir_w2_6 ++ lg00AdvFull_1_22_1_ir_w2_7)]

noncomputable def lg00AdvFull_0_7158_rr : PackedAdvice where
  la := ⟨[-26, -29], [53, 59], [121, 1], 245, 32⟩
  lb := ⟨[-28, -31], [57, 63], [121, 1], 245, 32⟩
  target := ⟨[-30, -35], [61, 71], [121, 1], 245, 32⟩
  scale := 135
  outLog := 127
  rounded :=
    [(lg00AdvFull_0_7158_rr_w0_0 ++ lg00AdvFull_0_7158_rr_w0_1 ++ lg00AdvFull_0_7158_rr_w0_2 ++
      lg00AdvFull_0_7158_rr_w0_3 ++ lg00AdvFull_0_7158_rr_w0_4 ++ lg00AdvFull_0_7158_rr_w0_5 ++
      lg00AdvFull_0_7158_rr_w0_6 ++ lg00AdvFull_0_7158_rr_w0_7 ++ lg00AdvFull_0_7158_rr_w0_8),
      (lg00AdvFull_0_7158_rr_w1_0 ++ lg00AdvFull_0_7158_rr_w1_1 ++ lg00AdvFull_0_7158_rr_w1_2 ++
      lg00AdvFull_0_7158_rr_w1_3 ++ lg00AdvFull_0_7158_rr_w1_4 ++ lg00AdvFull_0_7158_rr_w1_5 ++
      lg00AdvFull_0_7158_rr_w1_6 ++ lg00AdvFull_0_7158_rr_w1_7 ++ lg00AdvFull_0_7158_rr_w1_8),
      (lg00AdvFull_0_7158_rr_w2_0 ++ lg00AdvFull_0_7158_rr_w2_1 ++ lg00AdvFull_0_7158_rr_w2_2 ++
      lg00AdvFull_0_7158_rr_w2_3 ++ lg00AdvFull_0_7158_rr_w2_4 ++ lg00AdvFull_0_7158_rr_w2_5 ++
      lg00AdvFull_0_7158_rr_w2_6 ++ lg00AdvFull_0_7158_rr_w2_7 ++ lg00AdvFull_0_7158_rr_w2_8)]

noncomputable def lg00AdvFull_0_7159_ri : PackedAdvice where
  la := ⟨[-26, -29], [53, 59], [121, 1], 245, 32⟩
  lb := ⟨[-28, -31], [57, 63], [121, 1], 245, 32⟩
  target := ⟨[-30, -35], [61, 71], [121, 1], 245, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_7159_ri_w0_0 ++ lg00AdvFull_0_7159_ri_w0_1 ++ lg00AdvFull_0_7159_ri_w0_2 ++
      lg00AdvFull_0_7159_ri_w0_3 ++ lg00AdvFull_0_7159_ri_w0_4 ++ lg00AdvFull_0_7159_ri_w0_5 ++
      lg00AdvFull_0_7159_ri_w0_6 ++ lg00AdvFull_0_7159_ri_w0_7 ++ lg00AdvFull_0_7159_ri_w0_8),
      (lg00AdvFull_0_7159_ri_w1_0 ++ lg00AdvFull_0_7159_ri_w1_1 ++ lg00AdvFull_0_7159_ri_w1_2 ++
      lg00AdvFull_0_7159_ri_w1_3 ++ lg00AdvFull_0_7159_ri_w1_4 ++ lg00AdvFull_0_7159_ri_w1_5 ++
      lg00AdvFull_0_7159_ri_w1_6 ++ lg00AdvFull_0_7159_ri_w1_7 ++ lg00AdvFull_0_7159_ri_w1_8),
      (lg00AdvFull_0_7159_ri_w2_0 ++ lg00AdvFull_0_7159_ri_w2_1 ++ lg00AdvFull_0_7159_ri_w2_2 ++
      lg00AdvFull_0_7159_ri_w2_3 ++ lg00AdvFull_0_7159_ri_w2_4 ++ lg00AdvFull_0_7159_ri_w2_5 ++
      lg00AdvFull_0_7159_ri_w2_6 ++ lg00AdvFull_0_7159_ri_w2_7 ++ lg00AdvFull_0_7159_ri_w2_8)]

noncomputable def lg00AdvFull_0_7160_ri : PackedAdvice where
  la := ⟨[-26, -29], [53, 59], [121, 1], 245, 32⟩
  lb := ⟨[-28, -31], [57, 63], [121, 1], 245, 32⟩
  target := ⟨[-30, -35], [61, 71], [121, 1], 245, 32⟩
  scale := 135
  outLog := 127
  rounded :=
    [(lg00AdvFull_0_7160_ri_w0_0 ++ lg00AdvFull_0_7160_ri_w0_1 ++ lg00AdvFull_0_7160_ri_w0_2 ++
      lg00AdvFull_0_7160_ri_w0_3 ++ lg00AdvFull_0_7160_ri_w0_4 ++ lg00AdvFull_0_7160_ri_w0_5 ++
      lg00AdvFull_0_7160_ri_w0_6 ++ lg00AdvFull_0_7160_ri_w0_7 ++ lg00AdvFull_0_7160_ri_w0_8),
      (lg00AdvFull_0_7160_ri_w1_0 ++ lg00AdvFull_0_7160_ri_w1_1 ++ lg00AdvFull_0_7160_ri_w1_2 ++
      lg00AdvFull_0_7160_ri_w1_3 ++ lg00AdvFull_0_7160_ri_w1_4 ++ lg00AdvFull_0_7160_ri_w1_5 ++
      lg00AdvFull_0_7160_ri_w1_6 ++ lg00AdvFull_0_7160_ri_w1_7 ++ lg00AdvFull_0_7160_ri_w1_8),
      (lg00AdvFull_0_7160_ri_w2_0 ++ lg00AdvFull_0_7160_ri_w2_1 ++ lg00AdvFull_0_7160_ri_w2_2 ++
      lg00AdvFull_0_7160_ri_w2_3 ++ lg00AdvFull_0_7160_ri_w2_4 ++ lg00AdvFull_0_7160_ri_w2_5 ++
      lg00AdvFull_0_7160_ri_w2_6 ++ lg00AdvFull_0_7160_ri_w2_7 ++ lg00AdvFull_0_7160_ri_w2_8)]

noncomputable def lg00AdvFull_0_7161_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 248, 32⟩
  lb := ⟨[-28, -31], [57, 63], [113, 1], 248, 32⟩
  target := ⟨[-30, -35], [61, 71], [113, 1], 248, 32⟩
  scale := 135
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_7161_rr_w0_0 ++ lg00AdvFull_0_7161_rr_w0_1 ++ lg00AdvFull_0_7161_rr_w0_2 ++
      lg00AdvFull_0_7161_rr_w0_3 ++ lg00AdvFull_0_7161_rr_w0_4 ++ lg00AdvFull_0_7161_rr_w0_5 ++
      lg00AdvFull_0_7161_rr_w0_6 ++ lg00AdvFull_0_7161_rr_w0_7 ++ lg00AdvFull_0_7161_rr_w0_8),
      (lg00AdvFull_0_7161_rr_w1_0 ++ lg00AdvFull_0_7161_rr_w1_1 ++ lg00AdvFull_0_7161_rr_w1_2 ++
      lg00AdvFull_0_7161_rr_w1_3 ++ lg00AdvFull_0_7161_rr_w1_4 ++ lg00AdvFull_0_7161_rr_w1_5 ++
      lg00AdvFull_0_7161_rr_w1_6 ++ lg00AdvFull_0_7161_rr_w1_7 ++ lg00AdvFull_0_7161_rr_w1_8),
      (lg00AdvFull_0_7161_rr_w2_0 ++ lg00AdvFull_0_7161_rr_w2_1 ++ lg00AdvFull_0_7161_rr_w2_2 ++
      lg00AdvFull_0_7161_rr_w2_3 ++ lg00AdvFull_0_7161_rr_w2_4 ++ lg00AdvFull_0_7161_rr_w2_5 ++
      lg00AdvFull_0_7161_rr_w2_6 ++ lg00AdvFull_0_7161_rr_w2_7 ++ lg00AdvFull_0_7161_rr_w2_8)]

noncomputable def lg00AdvFull_0_7229_rr : PackedAdvice where
  la := ⟨[-30, -38], [61, 77], [155, 1], 242, 32⟩
  lb := ⟨[-29, -39], [59, 79], [155, 1], 242, 32⟩
  target := ⟨[-28, -38], [57, 77], [155, 1], 242, 32⟩
  scale := 134
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_7229_rr_w0_0 ++ lg00AdvFull_0_7229_rr_w0_1 ++ lg00AdvFull_0_7229_rr_w0_2 ++
      lg00AdvFull_0_7229_rr_w0_3 ++ lg00AdvFull_0_7229_rr_w0_4 ++ lg00AdvFull_0_7229_rr_w0_5 ++
      lg00AdvFull_0_7229_rr_w0_6 ++ lg00AdvFull_0_7229_rr_w0_7 ++ lg00AdvFull_0_7229_rr_w0_8 ++
      lg00AdvFull_0_7229_rr_w0_9 ++ lg00AdvFull_0_7229_rr_w0_10 ++ lg00AdvFull_0_7229_rr_w0_11),
      (lg00AdvFull_0_7229_rr_w1_0 ++ lg00AdvFull_0_7229_rr_w1_1 ++ lg00AdvFull_0_7229_rr_w1_2 ++
      lg00AdvFull_0_7229_rr_w1_3 ++ lg00AdvFull_0_7229_rr_w1_4 ++ lg00AdvFull_0_7229_rr_w1_5 ++
      lg00AdvFull_0_7229_rr_w1_6 ++ lg00AdvFull_0_7229_rr_w1_7 ++ lg00AdvFull_0_7229_rr_w1_8 ++
      lg00AdvFull_0_7229_rr_w1_9 ++ lg00AdvFull_0_7229_rr_w1_10 ++ lg00AdvFull_0_7229_rr_w1_11),
      (lg00AdvFull_0_7229_rr_w2_0 ++ lg00AdvFull_0_7229_rr_w2_1 ++ lg00AdvFull_0_7229_rr_w2_2 ++
      lg00AdvFull_0_7229_rr_w2_3 ++ lg00AdvFull_0_7229_rr_w2_4 ++ lg00AdvFull_0_7229_rr_w2_5 ++
      lg00AdvFull_0_7229_rr_w2_6 ++ lg00AdvFull_0_7229_rr_w2_7 ++ lg00AdvFull_0_7229_rr_w2_8 ++
      lg00AdvFull_0_7229_rr_w2_9 ++ lg00AdvFull_0_7229_rr_w2_10 ++ lg00AdvFull_0_7229_rr_w2_11)]

noncomputable def lg00AdvFull_0_7230_ri : PackedAdvice where
  la := ⟨[-30, -38], [61, 77], [155, 1], 242, 32⟩
  lb := ⟨[-29, -39], [59, 79], [155, 1], 242, 32⟩
  target := ⟨[-29, -38], [59, 77], [155, 1], 242, 32⟩
  scale := 134
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_7230_ri_w0_0 ++ lg00AdvFull_0_7230_ri_w0_1 ++ lg00AdvFull_0_7230_ri_w0_2 ++
      lg00AdvFull_0_7230_ri_w0_3 ++ lg00AdvFull_0_7230_ri_w0_4 ++ lg00AdvFull_0_7230_ri_w0_5 ++
      lg00AdvFull_0_7230_ri_w0_6 ++ lg00AdvFull_0_7230_ri_w0_7 ++ lg00AdvFull_0_7230_ri_w0_8 ++
      lg00AdvFull_0_7230_ri_w0_9 ++ lg00AdvFull_0_7230_ri_w0_10 ++ lg00AdvFull_0_7230_ri_w0_11),
      (lg00AdvFull_0_7230_ri_w1_0 ++ lg00AdvFull_0_7230_ri_w1_1 ++ lg00AdvFull_0_7230_ri_w1_2 ++
      lg00AdvFull_0_7230_ri_w1_3 ++ lg00AdvFull_0_7230_ri_w1_4 ++ lg00AdvFull_0_7230_ri_w1_5 ++
      lg00AdvFull_0_7230_ri_w1_6 ++ lg00AdvFull_0_7230_ri_w1_7 ++ lg00AdvFull_0_7230_ri_w1_8 ++
      lg00AdvFull_0_7230_ri_w1_9 ++ lg00AdvFull_0_7230_ri_w1_10 ++ lg00AdvFull_0_7230_ri_w1_11),
      (lg00AdvFull_0_7230_ri_w2_0 ++ lg00AdvFull_0_7230_ri_w2_1 ++ lg00AdvFull_0_7230_ri_w2_2 ++
      lg00AdvFull_0_7230_ri_w2_3 ++ lg00AdvFull_0_7230_ri_w2_4 ++ lg00AdvFull_0_7230_ri_w2_5 ++
      lg00AdvFull_0_7230_ri_w2_6 ++ lg00AdvFull_0_7230_ri_w2_7 ++ lg00AdvFull_0_7230_ri_w2_8 ++
      lg00AdvFull_0_7230_ri_w2_9 ++ lg00AdvFull_0_7230_ri_w2_10 ++ lg00AdvFull_0_7230_ri_w2_11)]

noncomputable def lg00AdvFull_0_7231_ri : PackedAdvice where
  la := ⟨[-30, -38], [61, 77], [157, 1], 242, 32⟩
  lb := ⟨[-29, -40], [59, 81], [157, 1], 242, 32⟩
  target := ⟨[-29, -39], [59, 79], [157, 1], 242, 32⟩
  scale := 135
  outLog := 127
  rounded :=
    [(lg00AdvFull_0_7231_ri_w0_0 ++ lg00AdvFull_0_7231_ri_w0_1 ++ lg00AdvFull_0_7231_ri_w0_2 ++
      lg00AdvFull_0_7231_ri_w0_3 ++ lg00AdvFull_0_7231_ri_w0_4 ++ lg00AdvFull_0_7231_ri_w0_5 ++
      lg00AdvFull_0_7231_ri_w0_6 ++ lg00AdvFull_0_7231_ri_w0_7 ++ lg00AdvFull_0_7231_ri_w0_8 ++
      lg00AdvFull_0_7231_ri_w0_9 ++ lg00AdvFull_0_7231_ri_w0_10 ++ lg00AdvFull_0_7231_ri_w0_11),
      (lg00AdvFull_0_7231_ri_w1_0 ++ lg00AdvFull_0_7231_ri_w1_1 ++ lg00AdvFull_0_7231_ri_w1_2 ++
      lg00AdvFull_0_7231_ri_w1_3 ++ lg00AdvFull_0_7231_ri_w1_4 ++ lg00AdvFull_0_7231_ri_w1_5 ++
      lg00AdvFull_0_7231_ri_w1_6 ++ lg00AdvFull_0_7231_ri_w1_7 ++ lg00AdvFull_0_7231_ri_w1_8 ++
      lg00AdvFull_0_7231_ri_w1_9 ++ lg00AdvFull_0_7231_ri_w1_10 ++ lg00AdvFull_0_7231_ri_w1_11),
      (lg00AdvFull_0_7231_ri_w2_0 ++ lg00AdvFull_0_7231_ri_w2_1 ++ lg00AdvFull_0_7231_ri_w2_2 ++
      lg00AdvFull_0_7231_ri_w2_3 ++ lg00AdvFull_0_7231_ri_w2_4 ++ lg00AdvFull_0_7231_ri_w2_5 ++
      lg00AdvFull_0_7231_ri_w2_6 ++ lg00AdvFull_0_7231_ri_w2_7 ++ lg00AdvFull_0_7231_ri_w2_8 ++
      lg00AdvFull_0_7231_ri_w2_9 ++ lg00AdvFull_0_7231_ri_w2_10 ++ lg00AdvFull_0_7231_ri_w2_11)]

noncomputable def lg00AdvFull_0_7232_rr : PackedAdvice where
  la := ⟨[-31, -38], [63, 77], [155, 1], 243, 32⟩
  lb := ⟨[-29, -39], [59, 79], [155, 1], 243, 32⟩
  target := ⟨[-28, -39], [57, 79], [155, 1], 243, 32⟩
  scale := 134
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_7232_rr_w0_0 ++ lg00AdvFull_0_7232_rr_w0_1 ++ lg00AdvFull_0_7232_rr_w0_2 ++
      lg00AdvFull_0_7232_rr_w0_3 ++ lg00AdvFull_0_7232_rr_w0_4 ++ lg00AdvFull_0_7232_rr_w0_5 ++
      lg00AdvFull_0_7232_rr_w0_6 ++ lg00AdvFull_0_7232_rr_w0_7 ++ lg00AdvFull_0_7232_rr_w0_8 ++
      lg00AdvFull_0_7232_rr_w0_9 ++ lg00AdvFull_0_7232_rr_w0_10 ++ lg00AdvFull_0_7232_rr_w0_11),
      (lg00AdvFull_0_7232_rr_w1_0 ++ lg00AdvFull_0_7232_rr_w1_1 ++ lg00AdvFull_0_7232_rr_w1_2 ++
      lg00AdvFull_0_7232_rr_w1_3 ++ lg00AdvFull_0_7232_rr_w1_4 ++ lg00AdvFull_0_7232_rr_w1_5 ++
      lg00AdvFull_0_7232_rr_w1_6 ++ lg00AdvFull_0_7232_rr_w1_7 ++ lg00AdvFull_0_7232_rr_w1_8 ++
      lg00AdvFull_0_7232_rr_w1_9 ++ lg00AdvFull_0_7232_rr_w1_10 ++ lg00AdvFull_0_7232_rr_w1_11),
      (lg00AdvFull_0_7232_rr_w2_0 ++ lg00AdvFull_0_7232_rr_w2_1 ++ lg00AdvFull_0_7232_rr_w2_2 ++
      lg00AdvFull_0_7232_rr_w2_3 ++ lg00AdvFull_0_7232_rr_w2_4 ++ lg00AdvFull_0_7232_rr_w2_5 ++
      lg00AdvFull_0_7232_rr_w2_6 ++ lg00AdvFull_0_7232_rr_w2_7 ++ lg00AdvFull_0_7232_rr_w2_8 ++
      lg00AdvFull_0_7232_rr_w2_9 ++ lg00AdvFull_0_7232_rr_w2_10 ++ lg00AdvFull_0_7232_rr_w2_11)]

noncomputable def lg00AdvFull_0_7233_rr : PackedAdvice where
  la := ⟨[-30, -38], [61, 77], [155, 1], 242, 32⟩
  lb := ⟨[-29, -39], [59, 79], [155, 1], 242, 32⟩
  target := ⟨[-29, -38], [59, 77], [155, 1], 242, 32⟩
  scale := 134
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_7233_rr_w0_0 ++ lg00AdvFull_0_7233_rr_w0_1 ++ lg00AdvFull_0_7233_rr_w0_2 ++
      lg00AdvFull_0_7233_rr_w0_3 ++ lg00AdvFull_0_7233_rr_w0_4 ++ lg00AdvFull_0_7233_rr_w0_5 ++
      lg00AdvFull_0_7233_rr_w0_6 ++ lg00AdvFull_0_7233_rr_w0_7 ++ lg00AdvFull_0_7233_rr_w0_8 ++
      lg00AdvFull_0_7233_rr_w0_9 ++ lg00AdvFull_0_7233_rr_w0_10 ++ lg00AdvFull_0_7233_rr_w0_11),
      (lg00AdvFull_0_7233_rr_w1_0 ++ lg00AdvFull_0_7233_rr_w1_1 ++ lg00AdvFull_0_7233_rr_w1_2 ++
      lg00AdvFull_0_7233_rr_w1_3 ++ lg00AdvFull_0_7233_rr_w1_4 ++ lg00AdvFull_0_7233_rr_w1_5 ++
      lg00AdvFull_0_7233_rr_w1_6 ++ lg00AdvFull_0_7233_rr_w1_7 ++ lg00AdvFull_0_7233_rr_w1_8 ++
      lg00AdvFull_0_7233_rr_w1_9 ++ lg00AdvFull_0_7233_rr_w1_10 ++ lg00AdvFull_0_7233_rr_w1_11),
      (lg00AdvFull_0_7233_rr_w2_0 ++ lg00AdvFull_0_7233_rr_w2_1 ++ lg00AdvFull_0_7233_rr_w2_2 ++
      lg00AdvFull_0_7233_rr_w2_3 ++ lg00AdvFull_0_7233_rr_w2_4 ++ lg00AdvFull_0_7233_rr_w2_5 ++
      lg00AdvFull_0_7233_rr_w2_6 ++ lg00AdvFull_0_7233_rr_w2_7 ++ lg00AdvFull_0_7233_rr_w2_8 ++
      lg00AdvFull_0_7233_rr_w2_9 ++ lg00AdvFull_0_7233_rr_w2_10 ++ lg00AdvFull_0_7233_rr_w2_11)]

noncomputable def lg00AdvFull_0_7235_rr : PackedAdvice where
  la := ⟨[-32, -39], [65, 79], [157, 1], 245, 32⟩
  lb := ⟨[-29, -39], [59, 79], [157, 1], 245, 32⟩
  target := ⟨[-30, -39], [61, 79], [157, 1], 245, 32⟩
  scale := 135
  outLog := 127
  rounded :=
    [(lg00AdvFull_0_7235_rr_w0_0 ++ lg00AdvFull_0_7235_rr_w0_1 ++ lg00AdvFull_0_7235_rr_w0_2 ++
      lg00AdvFull_0_7235_rr_w0_3 ++ lg00AdvFull_0_7235_rr_w0_4 ++ lg00AdvFull_0_7235_rr_w0_5 ++
      lg00AdvFull_0_7235_rr_w0_6 ++ lg00AdvFull_0_7235_rr_w0_7 ++ lg00AdvFull_0_7235_rr_w0_8 ++
      lg00AdvFull_0_7235_rr_w0_9 ++ lg00AdvFull_0_7235_rr_w0_10 ++ lg00AdvFull_0_7235_rr_w0_11),
      (lg00AdvFull_0_7235_rr_w1_0 ++ lg00AdvFull_0_7235_rr_w1_1 ++ lg00AdvFull_0_7235_rr_w1_2 ++
      lg00AdvFull_0_7235_rr_w1_3 ++ lg00AdvFull_0_7235_rr_w1_4 ++ lg00AdvFull_0_7235_rr_w1_5 ++
      lg00AdvFull_0_7235_rr_w1_6 ++ lg00AdvFull_0_7235_rr_w1_7 ++ lg00AdvFull_0_7235_rr_w1_8 ++
      lg00AdvFull_0_7235_rr_w1_9 ++ lg00AdvFull_0_7235_rr_w1_10 ++ lg00AdvFull_0_7235_rr_w1_11),
      (lg00AdvFull_0_7235_rr_w2_0 ++ lg00AdvFull_0_7235_rr_w2_1 ++ lg00AdvFull_0_7235_rr_w2_2 ++
      lg00AdvFull_0_7235_rr_w2_3 ++ lg00AdvFull_0_7235_rr_w2_4 ++ lg00AdvFull_0_7235_rr_w2_5 ++
      lg00AdvFull_0_7235_rr_w2_6 ++ lg00AdvFull_0_7235_rr_w2_7 ++ lg00AdvFull_0_7235_rr_w2_8 ++
      lg00AdvFull_0_7235_rr_w2_9 ++ lg00AdvFull_0_7235_rr_w2_10 ++ lg00AdvFull_0_7235_rr_w2_11),
      (lg00AdvFull_0_7235_rr_w3_0 ++ lg00AdvFull_0_7235_rr_w3_1 ++ lg00AdvFull_0_7235_rr_w3_2 ++
      lg00AdvFull_0_7235_rr_w3_3 ++ lg00AdvFull_0_7235_rr_w3_4 ++ lg00AdvFull_0_7235_rr_w3_5 ++
      lg00AdvFull_0_7235_rr_w3_6 ++ lg00AdvFull_0_7235_rr_w3_7 ++ lg00AdvFull_0_7235_rr_w3_8 ++
      lg00AdvFull_0_7235_rr_w3_9 ++ lg00AdvFull_0_7235_rr_w3_10 ++ lg00AdvFull_0_7235_rr_w3_11)]

noncomputable def lg00AdvFull_0_7236_rr : PackedAdvice where
  la := ⟨[-30, -38], [61, 77], [157, 1], 246, 32⟩
  lb := ⟨[-30, -40], [61, 81], [157, 1], 246, 32⟩
  target := ⟨[-30, -39], [61, 79], [157, 1], 246, 32⟩
  scale := 134
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_7236_rr_w0_0 ++ lg00AdvFull_0_7236_rr_w0_1 ++ lg00AdvFull_0_7236_rr_w0_2 ++
      lg00AdvFull_0_7236_rr_w0_3 ++ lg00AdvFull_0_7236_rr_w0_4 ++ lg00AdvFull_0_7236_rr_w0_5 ++
      lg00AdvFull_0_7236_rr_w0_6 ++ lg00AdvFull_0_7236_rr_w0_7 ++ lg00AdvFull_0_7236_rr_w0_8 ++
      lg00AdvFull_0_7236_rr_w0_9 ++ lg00AdvFull_0_7236_rr_w0_10 ++ lg00AdvFull_0_7236_rr_w0_11),
      (lg00AdvFull_0_7236_rr_w1_0 ++ lg00AdvFull_0_7236_rr_w1_1 ++ lg00AdvFull_0_7236_rr_w1_2 ++
      lg00AdvFull_0_7236_rr_w1_3 ++ lg00AdvFull_0_7236_rr_w1_4 ++ lg00AdvFull_0_7236_rr_w1_5 ++
      lg00AdvFull_0_7236_rr_w1_6 ++ lg00AdvFull_0_7236_rr_w1_7 ++ lg00AdvFull_0_7236_rr_w1_8 ++
      lg00AdvFull_0_7236_rr_w1_9 ++ lg00AdvFull_0_7236_rr_w1_10 ++ lg00AdvFull_0_7236_rr_w1_11),
      (lg00AdvFull_0_7236_rr_w2_0 ++ lg00AdvFull_0_7236_rr_w2_1 ++ lg00AdvFull_0_7236_rr_w2_2 ++
      lg00AdvFull_0_7236_rr_w2_3 ++ lg00AdvFull_0_7236_rr_w2_4 ++ lg00AdvFull_0_7236_rr_w2_5 ++
      lg00AdvFull_0_7236_rr_w2_6 ++ lg00AdvFull_0_7236_rr_w2_7 ++ lg00AdvFull_0_7236_rr_w2_8 ++
      lg00AdvFull_0_7236_rr_w2_9 ++ lg00AdvFull_0_7236_rr_w2_10 ++ lg00AdvFull_0_7236_rr_w2_11)]

noncomputable def lg00BookFull_0 : AdviceBook := [
  ([1, 0, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_0_0_ir), ([1, 0, 1],
    .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_0_1_ir), ([0, 45], .packed 128
    lg00AdvFull_0_45_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 46], .packed 128 lg00AdvZero
    lg00AdvZero lg00AdvFull_0_46_ri lg00AdvZero), ([0, 66], .packed 128 lg00AdvFull_0_66_rr
    lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 1, 0], .packed 128 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvFull_1_1_0_ir), ([1, 1, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_1_1_ir), ([0, 145], .packed 128 lg00AdvFull_0_145_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 146], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_146_ri lg00AdvZero),
    ([0, 147], .packed 128 lg00AdvFull_0_147_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 179],
    .packed 128 lg00AdvFull_0_179_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 186], .packed 128
    lg00AdvFull_0_186_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 187], .packed 128
    lg00AdvFull_0_187_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 2, 0], .packed 128 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvFull_1_2_0_ir), ([1, 2, 1], .packed 128 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvFull_1_2_1_ir), ([0, 309], .packed 128 lg00AdvFull_0_309_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 310], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_310_ri
    lg00AdvZero), ([0, 311], .packed 128 lg00AdvFull_0_311_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([1, 11, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_11_0_ir), ([1, 11,
    1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_11_1_ir), ([0, 380], .packed
    128 lg00AdvFull_0_380_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 381], .packed 128
    lg00AdvZero lg00AdvZero lg00AdvFull_0_381_ri lg00AdvZero), ([0, 405], .packed 128
    lg00AdvFull_0_405_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 10, 0], .packed 128 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvFull_1_10_0_ir), ([1, 10, 1], .packed 128 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvFull_1_10_1_ir), ([1, 12, 0], .packed 128 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvFull_1_12_0_ir), ([1, 12, 1], .packed 128 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvFull_1_12_1_ir), ([0, 743], .packed 128 lg00AdvFull_0_743_rr
    lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 744], .packed 128 lg00AdvZero lg00AdvZero
    lg00AdvFull_0_744_ri lg00AdvZero), ([0, 745], .packed 128 lg00AdvZero lg00AdvZero
    lg00AdvFull_0_745_ri lg00AdvZero), ([0, 746], .packed 128 lg00AdvFull_0_746_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 747], .packed 128 lg00AdvFull_0_747_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 842], .packed 128 lg00AdvFull_0_842_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([0, 849], .packed 128 lg00AdvFull_0_849_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 851],
    .packed 128 lg00AdvFull_0_851_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 9, 0], .packed 128
    lg00AdvZero lg00AdvZero lg00AdvZero lg00AdvFull_1_9_0_ir), ([1, 9, 1], .packed 128 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvFull_1_9_1_ir), ([1, 13, 0], .packed 128 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvFull_1_13_0_ir), ([1, 13, 1], .packed 128 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvFull_1_13_1_ir), ([0, 1500], .packed 128 lg00AdvFull_0_1500_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 1501], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_1501_ri
    lg00AdvZero), ([0, 1502], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_1502_ri
    lg00AdvZero), ([0, 1503], .packed 128 lg00AdvFull_0_1503_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1504], .packed 128 lg00AdvFull_0_1504_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1650], .packed 128 lg00AdvFull_0_1650_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 19, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_19_0_ir), ([1, 19, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_19_1_ir), ([0, 1729], .packed 128 lg00AdvFull_0_1729_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1730], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_1730_ri
    lg00AdvZero), ([0, 1731], .packed 128 lg00AdvFull_0_1731_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1763], .packed 128 lg00AdvFull_0_1763_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1777], .packed 128 lg00AdvFull_0_1777_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 1778], .packed 128 lg00AdvFull_0_1778_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 18, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_18_0_ir), ([1, 18, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_18_1_ir), ([1, 20, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_20_0_ir), ([1, 20, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_20_1_ir), ([0, 2428], .packed 128 lg00AdvFull_0_2428_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2429], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_2429_ri
    lg00AdvZero), ([0, 2430], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_2430_ri
    lg00AdvZero), ([0, 2431], .packed 128 lg00AdvFull_0_2431_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2432], .packed 128 lg00AdvFull_0_2432_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2578], .packed 128 lg00AdvFull_0_2578_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2585], .packed 128 lg00AdvFull_0_2585_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2586], .packed 128 lg00AdvFull_0_2586_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 23, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_23_0_ir), ([1, 23, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_23_1_ir), ([0, 2708], .packed 128 lg00AdvFull_0_2708_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 2709], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_2709_ri
    lg00AdvZero), ([0, 2710], .packed 128 lg00AdvFull_0_2710_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([3, 2745], .packed 128 lg00AdvFull_3_2745_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([2, 0], .packed 128 lg00AdvFull_2_0_rr lg00AdvZero lg00AdvZero lg00AdvZero),
    ([3, 2772], .packed 128 lg00AdvFull_3_2772_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([2, 1],
    .packed 128 lg00AdvFull_2_1_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2792], .packed 128
    lg00AdvFull_0_2792_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2793], .packed 128
    lg00AdvFull_0_2793_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 2794], .packed 128
    lg00AdvFull_0_2794_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([1, 5, 0], .packed 128 lg00AdvZero
    lg00AdvZero lg00AdvZero lg00AdvFull_1_5_0_ir), ([1, 5, 1], .packed 128 lg00AdvZero lg00AdvZero
    lg00AdvZero lg00AdvFull_1_5_1_ir), ([1, 6, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_6_0_ir), ([1, 6, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_6_1_ir), ([1, 4, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_4_0_ir), ([1, 4, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_4_1_ir), ([1, 7, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_7_0_ir), ([1, 7, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_7_1_ir), ([0, 3617], .packed 128 lg00AdvFull_0_3617_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 3618], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_3618_ri
    lg00AdvZero), ([0, 3619], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_3619_ri
    lg00AdvZero), ([0, 3674], .packed 128 lg00AdvFull_0_3674_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 3, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_3_0_ir), ([1, 3, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_3_1_ir), ([1, 8, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_8_0_ir), ([1, 8, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_8_1_ir), ([0, 4482], .packed 128 lg00AdvFull_0_4482_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 4483], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_4483_ri
    lg00AdvZero), ([0, 4484], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_4484_ri
    lg00AdvZero), ([0, 4485], .packed 128 lg00AdvFull_0_4485_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 15, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_15_0_ir), ([1, 15, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_15_1_ir), ([1, 16, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_16_0_ir), ([1, 16, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_16_1_ir), ([0, 5089], .packed 128 lg00AdvFull_0_5089_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 5090], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_5090_ri
    lg00AdvZero), ([0, 5091], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_5091_ri
    lg00AdvZero), ([0, 5150], .packed 128 lg00AdvFull_0_5150_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 14, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_14_0_ir), ([1, 14, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_14_1_ir), ([1, 17, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_17_0_ir), ([1, 17, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_17_1_ir), ([0, 6228], .packed 128 lg00AdvFull_0_6228_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 6229], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_6229_ri
    lg00AdvZero), ([0, 6230], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_6230_ri
    lg00AdvZero), ([0, 6231], .packed 128 lg00AdvFull_0_6231_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 6232], .packed 128 lg00AdvFull_0_6232_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 6350], .packed 128 lg00AdvFull_0_6350_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([1, 21, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_21_0_ir), ([1, 21, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_21_1_ir), ([1, 22, 0], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_22_0_ir), ([1, 22, 1], .packed 128 lg00AdvZero lg00AdvZero lg00AdvZero
    lg00AdvFull_1_22_1_ir), ([0, 7158], .packed 128 lg00AdvFull_0_7158_rr lg00AdvZero lg00AdvZero
    lg00AdvZero)]


end KAM.LG00Cert
