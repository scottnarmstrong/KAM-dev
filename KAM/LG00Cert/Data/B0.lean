/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Format
public import KAM.LG00Cert.Data.Leaves

/-!
# LG00 advice records and books, part 0 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- Character witness 0 (key [0, 2]). -/
noncomputable def lg00CharP0 : CertPoly LGF := ⟨lg00Char0_0⟩

/-- Character witness 1 (key [0, 4]). -/
noncomputable def lg00CharP1 : CertPoly LGF := ⟨lg00Char1_0⟩

/-- Character witness 2 (key [0, 6]). -/
noncomputable def lg00CharP2 : CertPoly LGF := ⟨lg00Char2_0⟩

/-- Character witness 3 (key [1, -5]). -/
noncomputable def lg00CharP3 : CertPoly LGF := ⟨lg00Char3_0⟩

/-- Character witness 4 (key [1, -3]). -/
noncomputable def lg00CharP4 : CertPoly LGF := ⟨lg00Char4_0⟩

/-- Character witness 5 (key [1, -1]). -/
noncomputable def lg00CharP5 : CertPoly LGF := ⟨lg00Char5_0⟩

/-- Character witness 6 (key [1, 1]). -/
noncomputable def lg00CharP6 : CertPoly LGF := ⟨lg00Char6_0⟩

/-- Character witness 7 (key [1, 3]). -/
noncomputable def lg00CharP7 : CertPoly LGF := ⟨lg00Char7_0⟩

/-- Character witness 8 (key [1, 5]). -/
noncomputable def lg00CharP8 : CertPoly LGF := ⟨lg00Char8_0⟩

/-- Character witness 9 (key [2, -4]). -/
noncomputable def lg00CharP9 : CertPoly LGF := ⟨lg00Char9_0⟩

/-- Character witness 10 (key [2, -2]). -/
noncomputable def lg00CharP10 : CertPoly LGF := ⟨lg00Char10_0⟩

/-- Character witness 11 (key [2, 0]). -/
noncomputable def lg00CharP11 : CertPoly LGF := ⟨lg00Char11_0⟩

/-- Character witness 12 (key [2, 2]). -/
noncomputable def lg00CharP12 : CertPoly LGF := ⟨lg00Char12_0⟩

/-- Character witness 13 (key [2, 4]). -/
noncomputable def lg00CharP13 : CertPoly LGF := ⟨lg00Char13_0⟩

/-- Character witness 14 (key [3, -3]). -/
noncomputable def lg00CharP14 : CertPoly LGF := ⟨lg00Char14_0⟩

/-- Character witness 15 (key [3, -1]). -/
noncomputable def lg00CharP15 : CertPoly LGF := ⟨lg00Char15_0⟩

/-- Character witness 16 (key [3, 1]). -/
noncomputable def lg00CharP16 : CertPoly LGF := ⟨lg00Char16_0⟩

/-- Character witness 17 (key [3, 3]). -/
noncomputable def lg00CharP17 : CertPoly LGF := ⟨lg00Char17_0⟩

/-- Character witness 18 (key [4, -2]). -/
noncomputable def lg00CharP18 : CertPoly LGF := ⟨lg00Char18_0⟩

/-- Character witness 19 (key [4, 0]). -/
noncomputable def lg00CharP19 : CertPoly LGF := ⟨lg00Char19_0⟩

/-- Character witness 20 (key [4, 2]). -/
noncomputable def lg00CharP20 : CertPoly LGF := ⟨lg00Char20_0⟩

/-- Character witness 21 (key [5, -1]). -/
noncomputable def lg00CharP21 : CertPoly LGF := ⟨lg00Char21_0⟩

/-- Character witness 22 (key [5, 1]). -/
noncomputable def lg00CharP22 : CertPoly LGF := ⟨lg00Char22_0⟩

/-- Character witness 23 (key [6, 0]). -/
noncomputable def lg00CharP23 : CertPoly LGF := ⟨lg00Char23_0⟩

/-- The advice of an empty real part (never read: `packedRealProduct` returns early). -/
noncomputable def lg00AdvZero : PackedAdvice :=
  ⟨⟨[0, 0], [1, 1], [1, 1], 1, 1⟩, ⟨[0, 0], [1, 1], [1, 1], 1, 1⟩,
    ⟨[0, 0], [1, 1], [1, 1], 1, 1⟩, 1, [], 0⟩

noncomputable def lg00AdvFull_1_0_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-24, -28], [47, 60], [110, 1], 268, 32⟩
  target := ⟨[-37, -45], [73, 94], [110, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_0_0_ir_w0_0 ++ lg00AdvFull_1_0_0_ir_w0_1 ++ lg00AdvFull_1_0_0_ir_w0_2 ++
      lg00AdvFull_1_0_0_ir_w0_3 ++ lg00AdvFull_1_0_0_ir_w0_4 ++ lg00AdvFull_1_0_0_ir_w0_5 ++
      lg00AdvFull_1_0_0_ir_w0_6 ++ lg00AdvFull_1_0_0_ir_w0_7), (lg00AdvFull_1_0_0_ir_w1_0 ++
      lg00AdvFull_1_0_0_ir_w1_1 ++ lg00AdvFull_1_0_0_ir_w1_2 ++ lg00AdvFull_1_0_0_ir_w1_3 ++
      lg00AdvFull_1_0_0_ir_w1_4 ++ lg00AdvFull_1_0_0_ir_w1_5 ++ lg00AdvFull_1_0_0_ir_w1_6 ++
      lg00AdvFull_1_0_0_ir_w1_7), (lg00AdvFull_1_0_0_ir_w2_0 ++ lg00AdvFull_1_0_0_ir_w2_1 ++
      lg00AdvFull_1_0_0_ir_w2_2 ++ lg00AdvFull_1_0_0_ir_w2_3 ++ lg00AdvFull_1_0_0_ir_w2_4 ++
      lg00AdvFull_1_0_0_ir_w2_5 ++ lg00AdvFull_1_0_0_ir_w2_6 ++ lg00AdvFull_1_0_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_0_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-24, -28], [47, 60], [110, 1], 268, 32⟩
  target := ⟨[-37, -46], [73, 95], [110, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_0_1_ir_w0_0 ++ lg00AdvFull_1_0_1_ir_w0_1 ++ lg00AdvFull_1_0_1_ir_w0_2 ++
      lg00AdvFull_1_0_1_ir_w0_3 ++ lg00AdvFull_1_0_1_ir_w0_4 ++ lg00AdvFull_1_0_1_ir_w0_5 ++
      lg00AdvFull_1_0_1_ir_w0_6 ++ lg00AdvFull_1_0_1_ir_w0_7), (lg00AdvFull_1_0_1_ir_w1_0 ++
      lg00AdvFull_1_0_1_ir_w1_1 ++ lg00AdvFull_1_0_1_ir_w1_2 ++ lg00AdvFull_1_0_1_ir_w1_3 ++
      lg00AdvFull_1_0_1_ir_w1_4 ++ lg00AdvFull_1_0_1_ir_w1_5 ++ lg00AdvFull_1_0_1_ir_w1_6 ++
      lg00AdvFull_1_0_1_ir_w1_7), (lg00AdvFull_1_0_1_ir_w2_0 ++ lg00AdvFull_1_0_1_ir_w2_1 ++
      lg00AdvFull_1_0_1_ir_w2_2 ++ lg00AdvFull_1_0_1_ir_w2_3 ++ lg00AdvFull_1_0_1_ir_w2_4 ++
      lg00AdvFull_1_0_1_ir_w2_5 ++ lg00AdvFull_1_0_1_ir_w2_6 ++ lg00AdvFull_1_0_1_ir_w2_7)]

noncomputable def lg00AdvFull_0_45_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [117, 1], 248, 32⟩
  lb := ⟨[-23, -33], [47, 67], [117, 1], 248, 32⟩
  target := ⟨[-20, -25], [41, 51], [117, 1], 248, 32⟩
  scale := 137
  outLog := 118
  rounded :=
    [(lg00AdvFull_0_45_rr_w0_0 ++ lg00AdvFull_0_45_rr_w0_1 ++ lg00AdvFull_0_45_rr_w0_2 ++
      lg00AdvFull_0_45_rr_w0_3 ++ lg00AdvFull_0_45_rr_w0_4 ++ lg00AdvFull_0_45_rr_w0_5 ++
      lg00AdvFull_0_45_rr_w0_6 ++ lg00AdvFull_0_45_rr_w0_7 ++ lg00AdvFull_0_45_rr_w0_8),
      (lg00AdvFull_0_45_rr_w1_0 ++ lg00AdvFull_0_45_rr_w1_1 ++ lg00AdvFull_0_45_rr_w1_2 ++
      lg00AdvFull_0_45_rr_w1_3 ++ lg00AdvFull_0_45_rr_w1_4 ++ lg00AdvFull_0_45_rr_w1_5 ++
      lg00AdvFull_0_45_rr_w1_6 ++ lg00AdvFull_0_45_rr_w1_7 ++ lg00AdvFull_0_45_rr_w1_8),
      (lg00AdvFull_0_45_rr_w2_0 ++ lg00AdvFull_0_45_rr_w2_1 ++ lg00AdvFull_0_45_rr_w2_2 ++
      lg00AdvFull_0_45_rr_w2_3 ++ lg00AdvFull_0_45_rr_w2_4 ++ lg00AdvFull_0_45_rr_w2_5 ++
      lg00AdvFull_0_45_rr_w2_6 ++ lg00AdvFull_0_45_rr_w2_7 ++ lg00AdvFull_0_45_rr_w2_8)]

noncomputable def lg00AdvFull_0_46_ri : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [117, 1], 193, 32⟩
  lb := ⟨[-23, -33], [48, 67], [117, 1], 193, 32⟩
  target := ⟨[-12, -19], [25, 36], [117, 1], 193, 32⟩
  scale := 138
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_46_ri_w0_0 ++ lg00AdvFull_0_46_ri_w0_1 ++ lg00AdvFull_0_46_ri_w0_2 ++
      lg00AdvFull_0_46_ri_w0_3 ++ lg00AdvFull_0_46_ri_w0_4 ++ lg00AdvFull_0_46_ri_w0_5 ++
      lg00AdvFull_0_46_ri_w0_6 ++ lg00AdvFull_0_46_ri_w0_7 ++ lg00AdvFull_0_46_ri_w0_8),
      (lg00AdvFull_0_46_ri_w1_0 ++ lg00AdvFull_0_46_ri_w1_1 ++ lg00AdvFull_0_46_ri_w1_2 ++
      lg00AdvFull_0_46_ri_w1_3 ++ lg00AdvFull_0_46_ri_w1_4 ++ lg00AdvFull_0_46_ri_w1_5 ++
      lg00AdvFull_0_46_ri_w1_6 ++ lg00AdvFull_0_46_ri_w1_7 ++ lg00AdvFull_0_46_ri_w1_8),
      (lg00AdvFull_0_46_ri_w2_0 ++ lg00AdvFull_0_46_ri_w2_1 ++ lg00AdvFull_0_46_ri_w2_2 ++
      lg00AdvFull_0_46_ri_w2_3 ++ lg00AdvFull_0_46_ri_w2_4 ++ lg00AdvFull_0_46_ri_w2_5 ++
      lg00AdvFull_0_46_ri_w2_6 ++ lg00AdvFull_0_46_ri_w2_7 ++ lg00AdvFull_0_46_ri_w2_8)]

noncomputable def lg00AdvFull_0_66_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 250, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 250, 32⟩
  target := ⟨[-26, -32], [53, 65], [101, 1], 250, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_66_rr_w0_0 ++ lg00AdvFull_0_66_rr_w0_1 ++ lg00AdvFull_0_66_rr_w0_2 ++
      lg00AdvFull_0_66_rr_w0_3 ++ lg00AdvFull_0_66_rr_w0_4 ++ lg00AdvFull_0_66_rr_w0_5 ++
      lg00AdvFull_0_66_rr_w0_6 ++ lg00AdvFull_0_66_rr_w0_7), (lg00AdvFull_0_66_rr_w1_0 ++
      lg00AdvFull_0_66_rr_w1_1 ++ lg00AdvFull_0_66_rr_w1_2 ++ lg00AdvFull_0_66_rr_w1_3 ++
      lg00AdvFull_0_66_rr_w1_4 ++ lg00AdvFull_0_66_rr_w1_5 ++ lg00AdvFull_0_66_rr_w1_6 ++
      lg00AdvFull_0_66_rr_w1_7), (lg00AdvFull_0_66_rr_w2_0 ++ lg00AdvFull_0_66_rr_w2_1 ++
      lg00AdvFull_0_66_rr_w2_2 ++ lg00AdvFull_0_66_rr_w2_3 ++ lg00AdvFull_0_66_rr_w2_4 ++
      lg00AdvFull_0_66_rr_w2_5 ++ lg00AdvFull_0_66_rr_w2_6 ++ lg00AdvFull_0_66_rr_w2_7)]

noncomputable def lg00AdvFull_1_1_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-39, -45], [75, 96], [113, 1], 269, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_1_0_ir_w0_0 ++ lg00AdvFull_1_1_0_ir_w0_1 ++ lg00AdvFull_1_1_0_ir_w0_2 ++
      lg00AdvFull_1_1_0_ir_w0_3 ++ lg00AdvFull_1_1_0_ir_w0_4 ++ lg00AdvFull_1_1_0_ir_w0_5 ++
      lg00AdvFull_1_1_0_ir_w0_6 ++ lg00AdvFull_1_1_0_ir_w0_7 ++ lg00AdvFull_1_1_0_ir_w0_8),
      (lg00AdvFull_1_1_0_ir_w1_0 ++ lg00AdvFull_1_1_0_ir_w1_1 ++ lg00AdvFull_1_1_0_ir_w1_2 ++
      lg00AdvFull_1_1_0_ir_w1_3 ++ lg00AdvFull_1_1_0_ir_w1_4 ++ lg00AdvFull_1_1_0_ir_w1_5 ++
      lg00AdvFull_1_1_0_ir_w1_6 ++ lg00AdvFull_1_1_0_ir_w1_7 ++ lg00AdvFull_1_1_0_ir_w1_8),
      (lg00AdvFull_1_1_0_ir_w2_0 ++ lg00AdvFull_1_1_0_ir_w2_1 ++ lg00AdvFull_1_1_0_ir_w2_2 ++
      lg00AdvFull_1_1_0_ir_w2_3 ++ lg00AdvFull_1_1_0_ir_w2_4 ++ lg00AdvFull_1_1_0_ir_w2_5 ++
      lg00AdvFull_1_1_0_ir_w2_6 ++ lg00AdvFull_1_1_0_ir_w2_7 ++ lg00AdvFull_1_1_0_ir_w2_8)]

noncomputable def lg00AdvFull_1_1_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-39, -45], [75, 97], [113, 1], 269, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_1_1_ir_w0_0 ++ lg00AdvFull_1_1_1_ir_w0_1 ++ lg00AdvFull_1_1_1_ir_w0_2 ++
      lg00AdvFull_1_1_1_ir_w0_3 ++ lg00AdvFull_1_1_1_ir_w0_4 ++ lg00AdvFull_1_1_1_ir_w0_5 ++
      lg00AdvFull_1_1_1_ir_w0_6 ++ lg00AdvFull_1_1_1_ir_w0_7 ++ lg00AdvFull_1_1_1_ir_w0_8),
      (lg00AdvFull_1_1_1_ir_w1_0 ++ lg00AdvFull_1_1_1_ir_w1_1 ++ lg00AdvFull_1_1_1_ir_w1_2 ++
      lg00AdvFull_1_1_1_ir_w1_3 ++ lg00AdvFull_1_1_1_ir_w1_4 ++ lg00AdvFull_1_1_1_ir_w1_5 ++
      lg00AdvFull_1_1_1_ir_w1_6 ++ lg00AdvFull_1_1_1_ir_w1_7 ++ lg00AdvFull_1_1_1_ir_w1_8),
      (lg00AdvFull_1_1_1_ir_w2_0 ++ lg00AdvFull_1_1_1_ir_w2_1 ++ lg00AdvFull_1_1_1_ir_w2_2 ++
      lg00AdvFull_1_1_1_ir_w2_3 ++ lg00AdvFull_1_1_1_ir_w2_4 ++ lg00AdvFull_1_1_1_ir_w2_5 ++
      lg00AdvFull_1_1_1_ir_w2_6 ++ lg00AdvFull_1_1_1_ir_w2_7 ++ lg00AdvFull_1_1_1_ir_w2_8)]

noncomputable def lg00AdvFull_0_145_rr : PackedAdvice where
  la := ⟨[-26, -32], [53, 65], [137, 1], 243, 32⟩
  lb := ⟨[-25, -36], [51, 73], [137, 1], 243, 32⟩
  target := ⟨[-26, -37], [53, 75], [137, 1], 243, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_145_rr_w0_0 ++ lg00AdvFull_0_145_rr_w0_1 ++ lg00AdvFull_0_145_rr_w0_2 ++
      lg00AdvFull_0_145_rr_w0_3 ++ lg00AdvFull_0_145_rr_w0_4 ++ lg00AdvFull_0_145_rr_w0_5 ++
      lg00AdvFull_0_145_rr_w0_6 ++ lg00AdvFull_0_145_rr_w0_7 ++ lg00AdvFull_0_145_rr_w0_8 ++
      lg00AdvFull_0_145_rr_w0_9), (lg00AdvFull_0_145_rr_w1_0 ++ lg00AdvFull_0_145_rr_w1_1 ++
      lg00AdvFull_0_145_rr_w1_2 ++ lg00AdvFull_0_145_rr_w1_3 ++ lg00AdvFull_0_145_rr_w1_4 ++
      lg00AdvFull_0_145_rr_w1_5 ++ lg00AdvFull_0_145_rr_w1_6 ++ lg00AdvFull_0_145_rr_w1_7 ++
      lg00AdvFull_0_145_rr_w1_8 ++ lg00AdvFull_0_145_rr_w1_9), (lg00AdvFull_0_145_rr_w2_0 ++
      lg00AdvFull_0_145_rr_w2_1 ++ lg00AdvFull_0_145_rr_w2_2 ++ lg00AdvFull_0_145_rr_w2_3 ++
      lg00AdvFull_0_145_rr_w2_4 ++ lg00AdvFull_0_145_rr_w2_5 ++ lg00AdvFull_0_145_rr_w2_6 ++
      lg00AdvFull_0_145_rr_w2_7 ++ lg00AdvFull_0_145_rr_w2_8 ++ lg00AdvFull_0_145_rr_w2_9)]

noncomputable def lg00AdvFull_0_146_ri : PackedAdvice where
  la := ⟨[-26, -32], [53, 65], [137, 1], 238, 32⟩
  lb := ⟨[-25, -36], [51, 73], [137, 1], 238, 32⟩
  target := ⟨[-27, -38], [54, 77], [137, 1], 238, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_146_ri_w0_0 ++ lg00AdvFull_0_146_ri_w0_1 ++ lg00AdvFull_0_146_ri_w0_2 ++
      lg00AdvFull_0_146_ri_w0_3 ++ lg00AdvFull_0_146_ri_w0_4 ++ lg00AdvFull_0_146_ri_w0_5 ++
      lg00AdvFull_0_146_ri_w0_6 ++ lg00AdvFull_0_146_ri_w0_7 ++ lg00AdvFull_0_146_ri_w0_8 ++
      lg00AdvFull_0_146_ri_w0_9), (lg00AdvFull_0_146_ri_w1_0 ++ lg00AdvFull_0_146_ri_w1_1 ++
      lg00AdvFull_0_146_ri_w1_2 ++ lg00AdvFull_0_146_ri_w1_3 ++ lg00AdvFull_0_146_ri_w1_4 ++
      lg00AdvFull_0_146_ri_w1_5 ++ lg00AdvFull_0_146_ri_w1_6 ++ lg00AdvFull_0_146_ri_w1_7 ++
      lg00AdvFull_0_146_ri_w1_8 ++ lg00AdvFull_0_146_ri_w1_9), (lg00AdvFull_0_146_ri_w2_0 ++
      lg00AdvFull_0_146_ri_w2_1 ++ lg00AdvFull_0_146_ri_w2_2 ++ lg00AdvFull_0_146_ri_w2_3 ++
      lg00AdvFull_0_146_ri_w2_4 ++ lg00AdvFull_0_146_ri_w2_5 ++ lg00AdvFull_0_146_ri_w2_6 ++
      lg00AdvFull_0_146_ri_w2_7 ++ lg00AdvFull_0_146_ri_w2_8 ++ lg00AdvFull_0_146_ri_w2_9)]

noncomputable def lg00AdvFull_0_147_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [123, 1], 247, 32⟩
  lb := ⟨[-25, -36], [51, 73], [123, 1], 247, 32⟩
  target := ⟨[-27, -38], [55, 77], [123, 1], 247, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_147_rr_w0_0 ++ lg00AdvFull_0_147_rr_w0_1 ++ lg00AdvFull_0_147_rr_w0_2 ++
      lg00AdvFull_0_147_rr_w0_3 ++ lg00AdvFull_0_147_rr_w0_4 ++ lg00AdvFull_0_147_rr_w0_5 ++
      lg00AdvFull_0_147_rr_w0_6 ++ lg00AdvFull_0_147_rr_w0_7 ++ lg00AdvFull_0_147_rr_w0_8),
      (lg00AdvFull_0_147_rr_w1_0 ++ lg00AdvFull_0_147_rr_w1_1 ++ lg00AdvFull_0_147_rr_w1_2 ++
      lg00AdvFull_0_147_rr_w1_3 ++ lg00AdvFull_0_147_rr_w1_4 ++ lg00AdvFull_0_147_rr_w1_5 ++
      lg00AdvFull_0_147_rr_w1_6 ++ lg00AdvFull_0_147_rr_w1_7 ++ lg00AdvFull_0_147_rr_w1_8),
      (lg00AdvFull_0_147_rr_w2_0 ++ lg00AdvFull_0_147_rr_w2_1 ++ lg00AdvFull_0_147_rr_w2_2 ++
      lg00AdvFull_0_147_rr_w2_3 ++ lg00AdvFull_0_147_rr_w2_4 ++ lg00AdvFull_0_147_rr_w2_5 ++
      lg00AdvFull_0_147_rr_w2_6 ++ lg00AdvFull_0_147_rr_w2_7 ++ lg00AdvFull_0_147_rr_w2_8)]

noncomputable def lg00AdvFull_0_179_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 250, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 250, 32⟩
  target := ⟨[-26, -32], [53, 65], [101, 1], 250, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_179_rr_w0_0 ++ lg00AdvFull_0_179_rr_w0_1 ++ lg00AdvFull_0_179_rr_w0_2 ++
      lg00AdvFull_0_179_rr_w0_3 ++ lg00AdvFull_0_179_rr_w0_4 ++ lg00AdvFull_0_179_rr_w0_5 ++
      lg00AdvFull_0_179_rr_w0_6 ++ lg00AdvFull_0_179_rr_w0_7), (lg00AdvFull_0_179_rr_w1_0 ++
      lg00AdvFull_0_179_rr_w1_1 ++ lg00AdvFull_0_179_rr_w1_2 ++ lg00AdvFull_0_179_rr_w1_3 ++
      lg00AdvFull_0_179_rr_w1_4 ++ lg00AdvFull_0_179_rr_w1_5 ++ lg00AdvFull_0_179_rr_w1_6 ++
      lg00AdvFull_0_179_rr_w1_7), (lg00AdvFull_0_179_rr_w2_0 ++ lg00AdvFull_0_179_rr_w2_1 ++
      lg00AdvFull_0_179_rr_w2_2 ++ lg00AdvFull_0_179_rr_w2_3 ++ lg00AdvFull_0_179_rr_w2_4 ++
      lg00AdvFull_0_179_rr_w2_5 ++ lg00AdvFull_0_179_rr_w2_6 ++ lg00AdvFull_0_179_rr_w2_7)]

noncomputable def lg00AdvFull_0_186_rr : PackedAdvice where
  la := ⟨[-26, -32], [53, 65], [115, 1], 240, 32⟩
  lb := ⟨[-20, -25], [41, 51], [115, 1], 240, 32⟩
  target := ⟨[-24, -30], [49, 61], [115, 1], 240, 32⟩
  scale := 135
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_186_rr_w0_0 ++ lg00AdvFull_0_186_rr_w0_1 ++ lg00AdvFull_0_186_rr_w0_2 ++
      lg00AdvFull_0_186_rr_w0_3 ++ lg00AdvFull_0_186_rr_w0_4 ++ lg00AdvFull_0_186_rr_w0_5 ++
      lg00AdvFull_0_186_rr_w0_6 ++ lg00AdvFull_0_186_rr_w0_7 ++ lg00AdvFull_0_186_rr_w0_8),
      (lg00AdvFull_0_186_rr_w1_0 ++ lg00AdvFull_0_186_rr_w1_1 ++ lg00AdvFull_0_186_rr_w1_2 ++
      lg00AdvFull_0_186_rr_w1_3 ++ lg00AdvFull_0_186_rr_w1_4 ++ lg00AdvFull_0_186_rr_w1_5 ++
      lg00AdvFull_0_186_rr_w1_6 ++ lg00AdvFull_0_186_rr_w1_7 ++ lg00AdvFull_0_186_rr_w1_8),
      (lg00AdvFull_0_186_rr_w2_0 ++ lg00AdvFull_0_186_rr_w2_1 ++ lg00AdvFull_0_186_rr_w2_2 ++
      lg00AdvFull_0_186_rr_w2_3 ++ lg00AdvFull_0_186_rr_w2_4 ++ lg00AdvFull_0_186_rr_w2_5 ++
      lg00AdvFull_0_186_rr_w2_6 ++ lg00AdvFull_0_186_rr_w2_7 ++ lg00AdvFull_0_186_rr_w2_8)]

noncomputable def lg00AdvFull_0_187_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 244, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 244, 32⟩
  target := ⟨[-25, -31], [51, 63], [101, 1], 244, 32⟩
  scale := 136
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_187_rr_w0_0 ++ lg00AdvFull_0_187_rr_w0_1 ++ lg00AdvFull_0_187_rr_w0_2 ++
      lg00AdvFull_0_187_rr_w0_3 ++ lg00AdvFull_0_187_rr_w0_4 ++ lg00AdvFull_0_187_rr_w0_5 ++
      lg00AdvFull_0_187_rr_w0_6 ++ lg00AdvFull_0_187_rr_w0_7), (lg00AdvFull_0_187_rr_w1_0 ++
      lg00AdvFull_0_187_rr_w1_1 ++ lg00AdvFull_0_187_rr_w1_2 ++ lg00AdvFull_0_187_rr_w1_3 ++
      lg00AdvFull_0_187_rr_w1_4 ++ lg00AdvFull_0_187_rr_w1_5 ++ lg00AdvFull_0_187_rr_w1_6 ++
      lg00AdvFull_0_187_rr_w1_7), (lg00AdvFull_0_187_rr_w2_0 ++ lg00AdvFull_0_187_rr_w2_1 ++
      lg00AdvFull_0_187_rr_w2_2 ++ lg00AdvFull_0_187_rr_w2_3 ++ lg00AdvFull_0_187_rr_w2_4 ++
      lg00AdvFull_0_187_rr_w2_5 ++ lg00AdvFull_0_187_rr_w2_6 ++ lg00AdvFull_0_187_rr_w2_7)]

noncomputable def lg00AdvFull_1_2_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [115, 1], 269, 32⟩
  lb := ⟨[-27, -30], [51, 65], [115, 1], 269, 32⟩
  target := ⟨[-41, -46], [78, 99], [115, 1], 269, 32⟩
  scale := 133
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_2_0_ir_w0_0 ++ lg00AdvFull_1_2_0_ir_w0_1 ++ lg00AdvFull_1_2_0_ir_w0_2 ++
      lg00AdvFull_1_2_0_ir_w0_3 ++ lg00AdvFull_1_2_0_ir_w0_4 ++ lg00AdvFull_1_2_0_ir_w0_5 ++
      lg00AdvFull_1_2_0_ir_w0_6 ++ lg00AdvFull_1_2_0_ir_w0_7 ++ lg00AdvFull_1_2_0_ir_w0_8),
      (lg00AdvFull_1_2_0_ir_w1_0 ++ lg00AdvFull_1_2_0_ir_w1_1 ++ lg00AdvFull_1_2_0_ir_w1_2 ++
      lg00AdvFull_1_2_0_ir_w1_3 ++ lg00AdvFull_1_2_0_ir_w1_4 ++ lg00AdvFull_1_2_0_ir_w1_5 ++
      lg00AdvFull_1_2_0_ir_w1_6 ++ lg00AdvFull_1_2_0_ir_w1_7 ++ lg00AdvFull_1_2_0_ir_w1_8),
      (lg00AdvFull_1_2_0_ir_w2_0 ++ lg00AdvFull_1_2_0_ir_w2_1 ++ lg00AdvFull_1_2_0_ir_w2_2 ++
      lg00AdvFull_1_2_0_ir_w2_3 ++ lg00AdvFull_1_2_0_ir_w2_4 ++ lg00AdvFull_1_2_0_ir_w2_5 ++
      lg00AdvFull_1_2_0_ir_w2_6 ++ lg00AdvFull_1_2_0_ir_w2_7 ++ lg00AdvFull_1_2_0_ir_w2_8)]

noncomputable def lg00AdvFull_1_2_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [115, 1], 269, 32⟩
  lb := ⟨[-27, -30], [51, 65], [115, 1], 269, 32⟩
  target := ⟨[-40, -46], [77, 99], [115, 1], 269, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_2_1_ir_w0_0 ++ lg00AdvFull_1_2_1_ir_w0_1 ++ lg00AdvFull_1_2_1_ir_w0_2 ++
      lg00AdvFull_1_2_1_ir_w0_3 ++ lg00AdvFull_1_2_1_ir_w0_4 ++ lg00AdvFull_1_2_1_ir_w0_5 ++
      lg00AdvFull_1_2_1_ir_w0_6 ++ lg00AdvFull_1_2_1_ir_w0_7 ++ lg00AdvFull_1_2_1_ir_w0_8),
      (lg00AdvFull_1_2_1_ir_w1_0 ++ lg00AdvFull_1_2_1_ir_w1_1 ++ lg00AdvFull_1_2_1_ir_w1_2 ++
      lg00AdvFull_1_2_1_ir_w1_3 ++ lg00AdvFull_1_2_1_ir_w1_4 ++ lg00AdvFull_1_2_1_ir_w1_5 ++
      lg00AdvFull_1_2_1_ir_w1_6 ++ lg00AdvFull_1_2_1_ir_w1_7 ++ lg00AdvFull_1_2_1_ir_w1_8),
      (lg00AdvFull_1_2_1_ir_w2_0 ++ lg00AdvFull_1_2_1_ir_w2_1 ++ lg00AdvFull_1_2_1_ir_w2_2 ++
      lg00AdvFull_1_2_1_ir_w2_3 ++ lg00AdvFull_1_2_1_ir_w2_4 ++ lg00AdvFull_1_2_1_ir_w2_5 ++
      lg00AdvFull_1_2_1_ir_w2_6 ++ lg00AdvFull_1_2_1_ir_w2_7 ++ lg00AdvFull_1_2_1_ir_w2_8)]

noncomputable def lg00AdvFull_0_309_rr : PackedAdvice where
  la := ⟨[-23, -29], [47, 59], [137, 1], 241, 32⟩
  lb := ⟨[-25, -39], [51, 79], [137, 1], 241, 32⟩
  target := ⟨[-27, -39], [55, 79], [137, 1], 241, 32⟩
  scale := 135
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_309_rr_w0_0 ++ lg00AdvFull_0_309_rr_w0_1 ++ lg00AdvFull_0_309_rr_w0_2 ++
      lg00AdvFull_0_309_rr_w0_3 ++ lg00AdvFull_0_309_rr_w0_4 ++ lg00AdvFull_0_309_rr_w0_5 ++
      lg00AdvFull_0_309_rr_w0_6 ++ lg00AdvFull_0_309_rr_w0_7 ++ lg00AdvFull_0_309_rr_w0_8 ++
      lg00AdvFull_0_309_rr_w0_9), (lg00AdvFull_0_309_rr_w1_0 ++ lg00AdvFull_0_309_rr_w1_1 ++
      lg00AdvFull_0_309_rr_w1_2 ++ lg00AdvFull_0_309_rr_w1_3 ++ lg00AdvFull_0_309_rr_w1_4 ++
      lg00AdvFull_0_309_rr_w1_5 ++ lg00AdvFull_0_309_rr_w1_6 ++ lg00AdvFull_0_309_rr_w1_7 ++
      lg00AdvFull_0_309_rr_w1_8 ++ lg00AdvFull_0_309_rr_w1_9), (lg00AdvFull_0_309_rr_w2_0 ++
      lg00AdvFull_0_309_rr_w2_1 ++ lg00AdvFull_0_309_rr_w2_2 ++ lg00AdvFull_0_309_rr_w2_3 ++
      lg00AdvFull_0_309_rr_w2_4 ++ lg00AdvFull_0_309_rr_w2_5 ++ lg00AdvFull_0_309_rr_w2_6 ++
      lg00AdvFull_0_309_rr_w2_7 ++ lg00AdvFull_0_309_rr_w2_8 ++ lg00AdvFull_0_309_rr_w2_9)]

noncomputable def lg00AdvFull_0_310_ri : PackedAdvice where
  la := ⟨[-23, -29], [47, 59], [137, 1], 240, 32⟩
  lb := ⟨[-25, -39], [51, 79], [137, 1], 240, 32⟩
  target := ⟨[-27, -40], [55, 81], [137, 1], 240, 32⟩
  scale := 135
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_310_ri_w0_0 ++ lg00AdvFull_0_310_ri_w0_1 ++ lg00AdvFull_0_310_ri_w0_2 ++
      lg00AdvFull_0_310_ri_w0_3 ++ lg00AdvFull_0_310_ri_w0_4 ++ lg00AdvFull_0_310_ri_w0_5 ++
      lg00AdvFull_0_310_ri_w0_6 ++ lg00AdvFull_0_310_ri_w0_7 ++ lg00AdvFull_0_310_ri_w0_8 ++
      lg00AdvFull_0_310_ri_w0_9), (lg00AdvFull_0_310_ri_w1_0 ++ lg00AdvFull_0_310_ri_w1_1 ++
      lg00AdvFull_0_310_ri_w1_2 ++ lg00AdvFull_0_310_ri_w1_3 ++ lg00AdvFull_0_310_ri_w1_4 ++
      lg00AdvFull_0_310_ri_w1_5 ++ lg00AdvFull_0_310_ri_w1_6 ++ lg00AdvFull_0_310_ri_w1_7 ++
      lg00AdvFull_0_310_ri_w1_8 ++ lg00AdvFull_0_310_ri_w1_9), (lg00AdvFull_0_310_ri_w2_0 ++
      lg00AdvFull_0_310_ri_w2_1 ++ lg00AdvFull_0_310_ri_w2_2 ++ lg00AdvFull_0_310_ri_w2_3 ++
      lg00AdvFull_0_310_ri_w2_4 ++ lg00AdvFull_0_310_ri_w2_5 ++ lg00AdvFull_0_310_ri_w2_6 ++
      lg00AdvFull_0_310_ri_w2_7 ++ lg00AdvFull_0_310_ri_w2_8 ++ lg00AdvFull_0_310_ri_w2_9)]

noncomputable def lg00AdvFull_0_311_rr : PackedAdvice where
  la := ⟨[-25, -32], [51, 65], [143, 1], 246, 32⟩
  lb := ⟨[-25, -39], [51, 79], [143, 1], 246, 32⟩
  target := ⟨[-28, -40], [57, 81], [143, 1], 246, 32⟩
  scale := 134
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_311_rr_w0_0 ++ lg00AdvFull_0_311_rr_w0_1 ++ lg00AdvFull_0_311_rr_w0_2 ++
      lg00AdvFull_0_311_rr_w0_3 ++ lg00AdvFull_0_311_rr_w0_4 ++ lg00AdvFull_0_311_rr_w0_5 ++
      lg00AdvFull_0_311_rr_w0_6 ++ lg00AdvFull_0_311_rr_w0_7 ++ lg00AdvFull_0_311_rr_w0_8 ++
      lg00AdvFull_0_311_rr_w0_9 ++ lg00AdvFull_0_311_rr_w0_10), (lg00AdvFull_0_311_rr_w1_0 ++
      lg00AdvFull_0_311_rr_w1_1 ++ lg00AdvFull_0_311_rr_w1_2 ++ lg00AdvFull_0_311_rr_w1_3 ++
      lg00AdvFull_0_311_rr_w1_4 ++ lg00AdvFull_0_311_rr_w1_5 ++ lg00AdvFull_0_311_rr_w1_6 ++
      lg00AdvFull_0_311_rr_w1_7 ++ lg00AdvFull_0_311_rr_w1_8 ++ lg00AdvFull_0_311_rr_w1_9 ++
      lg00AdvFull_0_311_rr_w1_10), (lg00AdvFull_0_311_rr_w2_0 ++ lg00AdvFull_0_311_rr_w2_1 ++
      lg00AdvFull_0_311_rr_w2_2 ++ lg00AdvFull_0_311_rr_w2_3 ++ lg00AdvFull_0_311_rr_w2_4 ++
      lg00AdvFull_0_311_rr_w2_5 ++ lg00AdvFull_0_311_rr_w2_6 ++ lg00AdvFull_0_311_rr_w2_7 ++
      lg00AdvFull_0_311_rr_w2_8 ++ lg00AdvFull_0_311_rr_w2_9 ++ lg00AdvFull_0_311_rr_w2_10)]

noncomputable def lg00AdvFull_1_11_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [97, 1], 265, 32⟩
  lb := ⟨[-20, -21], [42, 47], [97, 1], 265, 32⟩
  target := ⟨[-32, -36], [66, 76], [97, 1], 265, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_1_11_0_ir_w0_0 ++ lg00AdvFull_1_11_0_ir_w0_1 ++ lg00AdvFull_1_11_0_ir_w0_2 ++
      lg00AdvFull_1_11_0_ir_w0_3 ++ lg00AdvFull_1_11_0_ir_w0_4 ++ lg00AdvFull_1_11_0_ir_w0_5 ++
      lg00AdvFull_1_11_0_ir_w0_6), (lg00AdvFull_1_11_0_ir_w1_0 ++ lg00AdvFull_1_11_0_ir_w1_1 ++
      lg00AdvFull_1_11_0_ir_w1_2 ++ lg00AdvFull_1_11_0_ir_w1_3 ++ lg00AdvFull_1_11_0_ir_w1_4 ++
      lg00AdvFull_1_11_0_ir_w1_5 ++ lg00AdvFull_1_11_0_ir_w1_6), (lg00AdvFull_1_11_0_ir_w2_0 ++
      lg00AdvFull_1_11_0_ir_w2_1 ++ lg00AdvFull_1_11_0_ir_w2_2 ++ lg00AdvFull_1_11_0_ir_w2_3 ++
      lg00AdvFull_1_11_0_ir_w2_4 ++ lg00AdvFull_1_11_0_ir_w2_5 ++ lg00AdvFull_1_11_0_ir_w2_6)]

noncomputable def lg00AdvFull_1_11_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [97, 1], 265, 32⟩
  lb := ⟨[-20, -21], [42, 47], [97, 1], 265, 32⟩
  target := ⟨[-32, -36], [65, 76], [97, 1], 265, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_11_1_ir_w0_0 ++ lg00AdvFull_1_11_1_ir_w0_1 ++ lg00AdvFull_1_11_1_ir_w0_2 ++
      lg00AdvFull_1_11_1_ir_w0_3 ++ lg00AdvFull_1_11_1_ir_w0_4 ++ lg00AdvFull_1_11_1_ir_w0_5 ++
      lg00AdvFull_1_11_1_ir_w0_6), (lg00AdvFull_1_11_1_ir_w1_0 ++ lg00AdvFull_1_11_1_ir_w1_1 ++
      lg00AdvFull_1_11_1_ir_w1_2 ++ lg00AdvFull_1_11_1_ir_w1_3 ++ lg00AdvFull_1_11_1_ir_w1_4 ++
      lg00AdvFull_1_11_1_ir_w1_5 ++ lg00AdvFull_1_11_1_ir_w1_6), (lg00AdvFull_1_11_1_ir_w2_0 ++
      lg00AdvFull_1_11_1_ir_w2_1 ++ lg00AdvFull_1_11_1_ir_w2_2 ++ lg00AdvFull_1_11_1_ir_w2_3 ++
      lg00AdvFull_1_11_1_ir_w2_4 ++ lg00AdvFull_1_11_1_ir_w2_5 ++ lg00AdvFull_1_11_1_ir_w2_6)]

noncomputable def lg00AdvFull_0_380_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [99, 1], 248, 32⟩
  lb := ⟨[-23, -24], [47, 49], [99, 1], 248, 32⟩
  target := ⟨[-20, -25], [41, 51], [99, 1], 248, 32⟩
  scale := 137
  outLog := 119
  rounded :=
    [(lg00AdvFull_0_380_rr_w0_0 ++ lg00AdvFull_0_380_rr_w0_1 ++ lg00AdvFull_0_380_rr_w0_2 ++
      lg00AdvFull_0_380_rr_w0_3 ++ lg00AdvFull_0_380_rr_w0_4 ++ lg00AdvFull_0_380_rr_w0_5 ++
      lg00AdvFull_0_380_rr_w0_6 ++ lg00AdvFull_0_380_rr_w0_7), (lg00AdvFull_0_380_rr_w1_0 ++
      lg00AdvFull_0_380_rr_w1_1 ++ lg00AdvFull_0_380_rr_w1_2 ++ lg00AdvFull_0_380_rr_w1_3 ++
      lg00AdvFull_0_380_rr_w1_4 ++ lg00AdvFull_0_380_rr_w1_5 ++ lg00AdvFull_0_380_rr_w1_6 ++
      lg00AdvFull_0_380_rr_w1_7), (lg00AdvFull_0_380_rr_w2_0 ++ lg00AdvFull_0_380_rr_w2_1 ++
      lg00AdvFull_0_380_rr_w2_2 ++ lg00AdvFull_0_380_rr_w2_3 ++ lg00AdvFull_0_380_rr_w2_4 ++
      lg00AdvFull_0_380_rr_w2_5 ++ lg00AdvFull_0_380_rr_w2_6 ++ lg00AdvFull_0_380_rr_w2_7)]

noncomputable def lg00AdvFull_0_381_ri : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [100, 1], 195, 32⟩
  lb := ⟨[-22, -25], [46, 50], [100, 1], 195, 32⟩
  target := ⟨[-13, -15], [28, 31], [100, 1], 195, 32⟩
  scale := 139
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_381_ri_w0_0 ++ lg00AdvFull_0_381_ri_w0_1 ++ lg00AdvFull_0_381_ri_w0_2 ++
      lg00AdvFull_0_381_ri_w0_3 ++ lg00AdvFull_0_381_ri_w0_4 ++ lg00AdvFull_0_381_ri_w0_5 ++
      lg00AdvFull_0_381_ri_w0_6 ++ lg00AdvFull_0_381_ri_w0_7), (lg00AdvFull_0_381_ri_w1_0 ++
      lg00AdvFull_0_381_ri_w1_1 ++ lg00AdvFull_0_381_ri_w1_2 ++ lg00AdvFull_0_381_ri_w1_3 ++
      lg00AdvFull_0_381_ri_w1_4 ++ lg00AdvFull_0_381_ri_w1_5 ++ lg00AdvFull_0_381_ri_w1_6 ++
      lg00AdvFull_0_381_ri_w1_7), (lg00AdvFull_0_381_ri_w2_0 ++ lg00AdvFull_0_381_ri_w2_1 ++
      lg00AdvFull_0_381_ri_w2_2 ++ lg00AdvFull_0_381_ri_w2_3 ++ lg00AdvFull_0_381_ri_w2_4 ++
      lg00AdvFull_0_381_ri_w2_5 ++ lg00AdvFull_0_381_ri_w2_6 ++ lg00AdvFull_0_381_ri_w2_7)]

noncomputable def lg00AdvFull_0_405_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 251, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 251, 32⟩
  target := ⟨[-26, -31], [53, 63], [101, 1], 251, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_405_rr_w0_0 ++ lg00AdvFull_0_405_rr_w0_1 ++ lg00AdvFull_0_405_rr_w0_2 ++
      lg00AdvFull_0_405_rr_w0_3 ++ lg00AdvFull_0_405_rr_w0_4 ++ lg00AdvFull_0_405_rr_w0_5 ++
      lg00AdvFull_0_405_rr_w0_6 ++ lg00AdvFull_0_405_rr_w0_7), (lg00AdvFull_0_405_rr_w1_0 ++
      lg00AdvFull_0_405_rr_w1_1 ++ lg00AdvFull_0_405_rr_w1_2 ++ lg00AdvFull_0_405_rr_w1_3 ++
      lg00AdvFull_0_405_rr_w1_4 ++ lg00AdvFull_0_405_rr_w1_5 ++ lg00AdvFull_0_405_rr_w1_6 ++
      lg00AdvFull_0_405_rr_w1_7), (lg00AdvFull_0_405_rr_w2_0 ++ lg00AdvFull_0_405_rr_w2_1 ++
      lg00AdvFull_0_405_rr_w2_2 ++ lg00AdvFull_0_405_rr_w2_3 ++ lg00AdvFull_0_405_rr_w2_4 ++
      lg00AdvFull_0_405_rr_w2_5 ++ lg00AdvFull_0_405_rr_w2_6 ++ lg00AdvFull_0_405_rr_w2_7)]

noncomputable def lg00AdvFull_1_10_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [109, 1], 268, 32⟩
  lb := ⟨[-22, -30], [47, 59], [109, 1], 268, 32⟩
  target := ⟨[-35, -48], [74, 95], [109, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_10_0_ir_w0_0 ++ lg00AdvFull_1_10_0_ir_w0_1 ++ lg00AdvFull_1_10_0_ir_w0_2 ++
      lg00AdvFull_1_10_0_ir_w0_3 ++ lg00AdvFull_1_10_0_ir_w0_4 ++ lg00AdvFull_1_10_0_ir_w0_5 ++
      lg00AdvFull_1_10_0_ir_w0_6 ++ lg00AdvFull_1_10_0_ir_w0_7), (lg00AdvFull_1_10_0_ir_w1_0 ++
      lg00AdvFull_1_10_0_ir_w1_1 ++ lg00AdvFull_1_10_0_ir_w1_2 ++ lg00AdvFull_1_10_0_ir_w1_3 ++
      lg00AdvFull_1_10_0_ir_w1_4 ++ lg00AdvFull_1_10_0_ir_w1_5 ++ lg00AdvFull_1_10_0_ir_w1_6 ++
      lg00AdvFull_1_10_0_ir_w1_7), (lg00AdvFull_1_10_0_ir_w2_0 ++ lg00AdvFull_1_10_0_ir_w2_1 ++
      lg00AdvFull_1_10_0_ir_w2_2 ++ lg00AdvFull_1_10_0_ir_w2_3 ++ lg00AdvFull_1_10_0_ir_w2_4 ++
      lg00AdvFull_1_10_0_ir_w2_5 ++ lg00AdvFull_1_10_0_ir_w2_6 ++ lg00AdvFull_1_10_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_10_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [109, 1], 268, 32⟩
  lb := ⟨[-22, -30], [47, 59], [109, 1], 268, 32⟩
  target := ⟨[-35, -48], [73, 95], [109, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_10_1_ir_w0_0 ++ lg00AdvFull_1_10_1_ir_w0_1 ++ lg00AdvFull_1_10_1_ir_w0_2 ++
      lg00AdvFull_1_10_1_ir_w0_3 ++ lg00AdvFull_1_10_1_ir_w0_4 ++ lg00AdvFull_1_10_1_ir_w0_5 ++
      lg00AdvFull_1_10_1_ir_w0_6 ++ lg00AdvFull_1_10_1_ir_w0_7), (lg00AdvFull_1_10_1_ir_w1_0 ++
      lg00AdvFull_1_10_1_ir_w1_1 ++ lg00AdvFull_1_10_1_ir_w1_2 ++ lg00AdvFull_1_10_1_ir_w1_3 ++
      lg00AdvFull_1_10_1_ir_w1_4 ++ lg00AdvFull_1_10_1_ir_w1_5 ++ lg00AdvFull_1_10_1_ir_w1_6 ++
      lg00AdvFull_1_10_1_ir_w1_7), (lg00AdvFull_1_10_1_ir_w2_0 ++ lg00AdvFull_1_10_1_ir_w2_1 ++
      lg00AdvFull_1_10_1_ir_w2_2 ++ lg00AdvFull_1_10_1_ir_w2_3 ++ lg00AdvFull_1_10_1_ir_w2_4 ++
      lg00AdvFull_1_10_1_ir_w2_5 ++ lg00AdvFull_1_10_1_ir_w2_6 ++ lg00AdvFull_1_10_1_ir_w2_7)]

noncomputable def lg00AdvFull_1_12_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-24, -28], [48, 60], [110, 1], 268, 32⟩
  target := ⟨[-37, -45], [73, 94], [110, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_12_0_ir_w0_0 ++ lg00AdvFull_1_12_0_ir_w0_1 ++ lg00AdvFull_1_12_0_ir_w0_2 ++
      lg00AdvFull_1_12_0_ir_w0_3 ++ lg00AdvFull_1_12_0_ir_w0_4 ++ lg00AdvFull_1_12_0_ir_w0_5 ++
      lg00AdvFull_1_12_0_ir_w0_6 ++ lg00AdvFull_1_12_0_ir_w0_7), (lg00AdvFull_1_12_0_ir_w1_0 ++
      lg00AdvFull_1_12_0_ir_w1_1 ++ lg00AdvFull_1_12_0_ir_w1_2 ++ lg00AdvFull_1_12_0_ir_w1_3 ++
      lg00AdvFull_1_12_0_ir_w1_4 ++ lg00AdvFull_1_12_0_ir_w1_5 ++ lg00AdvFull_1_12_0_ir_w1_6 ++
      lg00AdvFull_1_12_0_ir_w1_7), (lg00AdvFull_1_12_0_ir_w2_0 ++ lg00AdvFull_1_12_0_ir_w2_1 ++
      lg00AdvFull_1_12_0_ir_w2_2 ++ lg00AdvFull_1_12_0_ir_w2_3 ++ lg00AdvFull_1_12_0_ir_w2_4 ++
      lg00AdvFull_1_12_0_ir_w2_5 ++ lg00AdvFull_1_12_0_ir_w2_6 ++ lg00AdvFull_1_12_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_12_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-24, -28], [48, 60], [110, 1], 268, 32⟩
  target := ⟨[-38, -46], [75, 96], [110, 1], 268, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_12_1_ir_w0_0 ++ lg00AdvFull_1_12_1_ir_w0_1 ++ lg00AdvFull_1_12_1_ir_w0_2 ++
      lg00AdvFull_1_12_1_ir_w0_3 ++ lg00AdvFull_1_12_1_ir_w0_4 ++ lg00AdvFull_1_12_1_ir_w0_5 ++
      lg00AdvFull_1_12_1_ir_w0_6 ++ lg00AdvFull_1_12_1_ir_w0_7), (lg00AdvFull_1_12_1_ir_w1_0 ++
      lg00AdvFull_1_12_1_ir_w1_1 ++ lg00AdvFull_1_12_1_ir_w1_2 ++ lg00AdvFull_1_12_1_ir_w1_3 ++
      lg00AdvFull_1_12_1_ir_w1_4 ++ lg00AdvFull_1_12_1_ir_w1_5 ++ lg00AdvFull_1_12_1_ir_w1_6 ++
      lg00AdvFull_1_12_1_ir_w1_7), (lg00AdvFull_1_12_1_ir_w2_0 ++ lg00AdvFull_1_12_1_ir_w2_1 ++
      lg00AdvFull_1_12_1_ir_w2_2 ++ lg00AdvFull_1_12_1_ir_w2_3 ++ lg00AdvFull_1_12_1_ir_w2_4 ++
      lg00AdvFull_1_12_1_ir_w2_5 ++ lg00AdvFull_1_12_1_ir_w2_6 ++ lg00AdvFull_1_12_1_ir_w2_7)]

noncomputable def lg00AdvFull_0_743_rr : PackedAdvice where
  la := ⟨[-26, -30], [53, 61], [127, 1], 243, 32⟩
  lb := ⟨[-25, -33], [51, 67], [127, 1], 243, 32⟩
  target := ⟨[-28, -37], [57, 75], [127, 1], 243, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_743_rr_w0_0 ++ lg00AdvFull_0_743_rr_w0_1 ++ lg00AdvFull_0_743_rr_w0_2 ++
      lg00AdvFull_0_743_rr_w0_3 ++ lg00AdvFull_0_743_rr_w0_4 ++ lg00AdvFull_0_743_rr_w0_5 ++
      lg00AdvFull_0_743_rr_w0_6 ++ lg00AdvFull_0_743_rr_w0_7 ++ lg00AdvFull_0_743_rr_w0_8 ++
      lg00AdvFull_0_743_rr_w0_9), (lg00AdvFull_0_743_rr_w1_0 ++ lg00AdvFull_0_743_rr_w1_1 ++
      lg00AdvFull_0_743_rr_w1_2 ++ lg00AdvFull_0_743_rr_w1_3 ++ lg00AdvFull_0_743_rr_w1_4 ++
      lg00AdvFull_0_743_rr_w1_5 ++ lg00AdvFull_0_743_rr_w1_6 ++ lg00AdvFull_0_743_rr_w1_7 ++
      lg00AdvFull_0_743_rr_w1_8 ++ lg00AdvFull_0_743_rr_w1_9), (lg00AdvFull_0_743_rr_w2_0 ++
      lg00AdvFull_0_743_rr_w2_1 ++ lg00AdvFull_0_743_rr_w2_2 ++ lg00AdvFull_0_743_rr_w2_3 ++
      lg00AdvFull_0_743_rr_w2_4 ++ lg00AdvFull_0_743_rr_w2_5 ++ lg00AdvFull_0_743_rr_w2_6 ++
      lg00AdvFull_0_743_rr_w2_7 ++ lg00AdvFull_0_743_rr_w2_8 ++ lg00AdvFull_0_743_rr_w2_9)]

noncomputable def lg00AdvFull_0_744_ri : PackedAdvice where
  la := ⟨[-26, -30], [53, 61], [127, 1], 239, 32⟩
  lb := ⟨[-25, -33], [51, 67], [127, 1], 239, 32⟩
  target := ⟨[-29, -36], [58, 73], [127, 1], 239, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_744_ri_w0_0 ++ lg00AdvFull_0_744_ri_w0_1 ++ lg00AdvFull_0_744_ri_w0_2 ++
      lg00AdvFull_0_744_ri_w0_3 ++ lg00AdvFull_0_744_ri_w0_4 ++ lg00AdvFull_0_744_ri_w0_5 ++
      lg00AdvFull_0_744_ri_w0_6 ++ lg00AdvFull_0_744_ri_w0_7 ++ lg00AdvFull_0_744_ri_w0_8 ++
      lg00AdvFull_0_744_ri_w0_9), (lg00AdvFull_0_744_ri_w1_0 ++ lg00AdvFull_0_744_ri_w1_1 ++
      lg00AdvFull_0_744_ri_w1_2 ++ lg00AdvFull_0_744_ri_w1_3 ++ lg00AdvFull_0_744_ri_w1_4 ++
      lg00AdvFull_0_744_ri_w1_5 ++ lg00AdvFull_0_744_ri_w1_6 ++ lg00AdvFull_0_744_ri_w1_7 ++
      lg00AdvFull_0_744_ri_w1_8 ++ lg00AdvFull_0_744_ri_w1_9), (lg00AdvFull_0_744_ri_w2_0 ++
      lg00AdvFull_0_744_ri_w2_1 ++ lg00AdvFull_0_744_ri_w2_2 ++ lg00AdvFull_0_744_ri_w2_3 ++
      lg00AdvFull_0_744_ri_w2_4 ++ lg00AdvFull_0_744_ri_w2_5 ++ lg00AdvFull_0_744_ri_w2_6 ++
      lg00AdvFull_0_744_ri_w2_7 ++ lg00AdvFull_0_744_ri_w2_8 ++ lg00AdvFull_0_744_ri_w2_9)]

noncomputable def lg00AdvFull_0_745_ri : PackedAdvice where
  la := ⟨[-26, -30], [53, 61], [127, 1], 241, 32⟩
  lb := ⟨[-25, -33], [51, 67], [127, 1], 241, 32⟩
  target := ⟨[-29, -38], [59, 77], [127, 1], 241, 32⟩
  scale := 135
  outLog := 127
  rounded :=
    [(lg00AdvFull_0_745_ri_w0_0 ++ lg00AdvFull_0_745_ri_w0_1 ++ lg00AdvFull_0_745_ri_w0_2 ++
      lg00AdvFull_0_745_ri_w0_3 ++ lg00AdvFull_0_745_ri_w0_4 ++ lg00AdvFull_0_745_ri_w0_5 ++
      lg00AdvFull_0_745_ri_w0_6 ++ lg00AdvFull_0_745_ri_w0_7 ++ lg00AdvFull_0_745_ri_w0_8 ++
      lg00AdvFull_0_745_ri_w0_9), (lg00AdvFull_0_745_ri_w1_0 ++ lg00AdvFull_0_745_ri_w1_1 ++
      lg00AdvFull_0_745_ri_w1_2 ++ lg00AdvFull_0_745_ri_w1_3 ++ lg00AdvFull_0_745_ri_w1_4 ++
      lg00AdvFull_0_745_ri_w1_5 ++ lg00AdvFull_0_745_ri_w1_6 ++ lg00AdvFull_0_745_ri_w1_7 ++
      lg00AdvFull_0_745_ri_w1_8 ++ lg00AdvFull_0_745_ri_w1_9), (lg00AdvFull_0_745_ri_w2_0 ++
      lg00AdvFull_0_745_ri_w2_1 ++ lg00AdvFull_0_745_ri_w2_2 ++ lg00AdvFull_0_745_ri_w2_3 ++
      lg00AdvFull_0_745_ri_w2_4 ++ lg00AdvFull_0_745_ri_w2_5 ++ lg00AdvFull_0_745_ri_w2_6 ++
      lg00AdvFull_0_745_ri_w2_7 ++ lg00AdvFull_0_745_ri_w2_8 ++ lg00AdvFull_0_745_ri_w2_9)]

noncomputable def lg00AdvFull_0_746_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [117, 1], 245, 32⟩
  lb := ⟨[-25, -33], [51, 67], [117, 1], 245, 32⟩
  target := ⟨[-28, -37], [57, 75], [117, 1], 245, 32⟩
  scale := 135
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_746_rr_w0_0 ++ lg00AdvFull_0_746_rr_w0_1 ++ lg00AdvFull_0_746_rr_w0_2 ++
      lg00AdvFull_0_746_rr_w0_3 ++ lg00AdvFull_0_746_rr_w0_4 ++ lg00AdvFull_0_746_rr_w0_5 ++
      lg00AdvFull_0_746_rr_w0_6 ++ lg00AdvFull_0_746_rr_w0_7 ++ lg00AdvFull_0_746_rr_w0_8),
      (lg00AdvFull_0_746_rr_w1_0 ++ lg00AdvFull_0_746_rr_w1_1 ++ lg00AdvFull_0_746_rr_w1_2 ++
      lg00AdvFull_0_746_rr_w1_3 ++ lg00AdvFull_0_746_rr_w1_4 ++ lg00AdvFull_0_746_rr_w1_5 ++
      lg00AdvFull_0_746_rr_w1_6 ++ lg00AdvFull_0_746_rr_w1_7 ++ lg00AdvFull_0_746_rr_w1_8),
      (lg00AdvFull_0_746_rr_w2_0 ++ lg00AdvFull_0_746_rr_w2_1 ++ lg00AdvFull_0_746_rr_w2_2 ++
      lg00AdvFull_0_746_rr_w2_3 ++ lg00AdvFull_0_746_rr_w2_4 ++ lg00AdvFull_0_746_rr_w2_5 ++
      lg00AdvFull_0_746_rr_w2_6 ++ lg00AdvFull_0_746_rr_w2_7 ++ lg00AdvFull_0_746_rr_w2_8)]

noncomputable def lg00AdvFull_0_747_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [117, 1], 246, 32⟩
  lb := ⟨[-25, -33], [51, 67], [117, 1], 246, 32⟩
  target := ⟨[-28, -36], [57, 73], [117, 1], 246, 32⟩
  scale := 135
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_747_rr_w0_0 ++ lg00AdvFull_0_747_rr_w0_1 ++ lg00AdvFull_0_747_rr_w0_2 ++
      lg00AdvFull_0_747_rr_w0_3 ++ lg00AdvFull_0_747_rr_w0_4 ++ lg00AdvFull_0_747_rr_w0_5 ++
      lg00AdvFull_0_747_rr_w0_6 ++ lg00AdvFull_0_747_rr_w0_7 ++ lg00AdvFull_0_747_rr_w0_8),
      (lg00AdvFull_0_747_rr_w1_0 ++ lg00AdvFull_0_747_rr_w1_1 ++ lg00AdvFull_0_747_rr_w1_2 ++
      lg00AdvFull_0_747_rr_w1_3 ++ lg00AdvFull_0_747_rr_w1_4 ++ lg00AdvFull_0_747_rr_w1_5 ++
      lg00AdvFull_0_747_rr_w1_6 ++ lg00AdvFull_0_747_rr_w1_7 ++ lg00AdvFull_0_747_rr_w1_8),
      (lg00AdvFull_0_747_rr_w2_0 ++ lg00AdvFull_0_747_rr_w2_1 ++ lg00AdvFull_0_747_rr_w2_2 ++
      lg00AdvFull_0_747_rr_w2_3 ++ lg00AdvFull_0_747_rr_w2_4 ++ lg00AdvFull_0_747_rr_w2_5 ++
      lg00AdvFull_0_747_rr_w2_6 ++ lg00AdvFull_0_747_rr_w2_7 ++ lg00AdvFull_0_747_rr_w2_8)]

noncomputable def lg00AdvFull_0_842_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 250, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 250, 32⟩
  target := ⟨[-26, -32], [53, 65], [101, 1], 250, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_842_rr_w0_0 ++ lg00AdvFull_0_842_rr_w0_1 ++ lg00AdvFull_0_842_rr_w0_2 ++
      lg00AdvFull_0_842_rr_w0_3 ++ lg00AdvFull_0_842_rr_w0_4 ++ lg00AdvFull_0_842_rr_w0_5 ++
      lg00AdvFull_0_842_rr_w0_6 ++ lg00AdvFull_0_842_rr_w0_7), (lg00AdvFull_0_842_rr_w1_0 ++
      lg00AdvFull_0_842_rr_w1_1 ++ lg00AdvFull_0_842_rr_w1_2 ++ lg00AdvFull_0_842_rr_w1_3 ++
      lg00AdvFull_0_842_rr_w1_4 ++ lg00AdvFull_0_842_rr_w1_5 ++ lg00AdvFull_0_842_rr_w1_6 ++
      lg00AdvFull_0_842_rr_w1_7), (lg00AdvFull_0_842_rr_w2_0 ++ lg00AdvFull_0_842_rr_w2_1 ++
      lg00AdvFull_0_842_rr_w2_2 ++ lg00AdvFull_0_842_rr_w2_3 ++ lg00AdvFull_0_842_rr_w2_4 ++
      lg00AdvFull_0_842_rr_w2_5 ++ lg00AdvFull_0_842_rr_w2_6 ++ lg00AdvFull_0_842_rr_w2_7)]

noncomputable def lg00AdvFull_0_849_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [115, 1], 241, 32⟩
  lb := ⟨[-26, -32], [53, 65], [115, 1], 241, 32⟩
  target := ⟨[-24, -30], [49, 61], [115, 1], 241, 32⟩
  scale := 135
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_849_rr_w0_0 ++ lg00AdvFull_0_849_rr_w0_1 ++ lg00AdvFull_0_849_rr_w0_2 ++
      lg00AdvFull_0_849_rr_w0_3 ++ lg00AdvFull_0_849_rr_w0_4 ++ lg00AdvFull_0_849_rr_w0_5 ++
      lg00AdvFull_0_849_rr_w0_6 ++ lg00AdvFull_0_849_rr_w0_7 ++ lg00AdvFull_0_849_rr_w0_8),
      (lg00AdvFull_0_849_rr_w1_0 ++ lg00AdvFull_0_849_rr_w1_1 ++ lg00AdvFull_0_849_rr_w1_2 ++
      lg00AdvFull_0_849_rr_w1_3 ++ lg00AdvFull_0_849_rr_w1_4 ++ lg00AdvFull_0_849_rr_w1_5 ++
      lg00AdvFull_0_849_rr_w1_6 ++ lg00AdvFull_0_849_rr_w1_7 ++ lg00AdvFull_0_849_rr_w1_8),
      (lg00AdvFull_0_849_rr_w2_0 ++ lg00AdvFull_0_849_rr_w2_1 ++ lg00AdvFull_0_849_rr_w2_2 ++
      lg00AdvFull_0_849_rr_w2_3 ++ lg00AdvFull_0_849_rr_w2_4 ++ lg00AdvFull_0_849_rr_w2_5 ++
      lg00AdvFull_0_849_rr_w2_6 ++ lg00AdvFull_0_849_rr_w2_7 ++ lg00AdvFull_0_849_rr_w2_8)]

noncomputable def lg00AdvFull_0_851_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 245, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 245, 32⟩
  target := ⟨[-25, -29], [50, 59], [101, 1], 245, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_851_rr_w0_0 ++ lg00AdvFull_0_851_rr_w0_1 ++ lg00AdvFull_0_851_rr_w0_2 ++
      lg00AdvFull_0_851_rr_w0_3 ++ lg00AdvFull_0_851_rr_w0_4 ++ lg00AdvFull_0_851_rr_w0_5 ++
      lg00AdvFull_0_851_rr_w0_6 ++ lg00AdvFull_0_851_rr_w0_7), (lg00AdvFull_0_851_rr_w1_0 ++
      lg00AdvFull_0_851_rr_w1_1 ++ lg00AdvFull_0_851_rr_w1_2 ++ lg00AdvFull_0_851_rr_w1_3 ++
      lg00AdvFull_0_851_rr_w1_4 ++ lg00AdvFull_0_851_rr_w1_5 ++ lg00AdvFull_0_851_rr_w1_6 ++
      lg00AdvFull_0_851_rr_w1_7), (lg00AdvFull_0_851_rr_w2_0 ++ lg00AdvFull_0_851_rr_w2_1 ++
      lg00AdvFull_0_851_rr_w2_2 ++ lg00AdvFull_0_851_rr_w2_3 ++ lg00AdvFull_0_851_rr_w2_4 ++
      lg00AdvFull_0_851_rr_w2_5 ++ lg00AdvFull_0_851_rr_w2_6 ++ lg00AdvFull_0_851_rr_w2_7)]

noncomputable def lg00AdvFull_1_9_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [112, 1], 269, 32⟩
  lb := ⟨[-22, -32], [49, 62], [112, 1], 269, 32⟩
  target := ⟨[-35, -50], [75, 96], [112, 1], 269, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_9_0_ir_w0_0 ++ lg00AdvFull_1_9_0_ir_w0_1 ++ lg00AdvFull_1_9_0_ir_w0_2 ++
      lg00AdvFull_1_9_0_ir_w0_3 ++ lg00AdvFull_1_9_0_ir_w0_4 ++ lg00AdvFull_1_9_0_ir_w0_5 ++
      lg00AdvFull_1_9_0_ir_w0_6 ++ lg00AdvFull_1_9_0_ir_w0_7), (lg00AdvFull_1_9_0_ir_w1_0 ++
      lg00AdvFull_1_9_0_ir_w1_1 ++ lg00AdvFull_1_9_0_ir_w1_2 ++ lg00AdvFull_1_9_0_ir_w1_3 ++
      lg00AdvFull_1_9_0_ir_w1_4 ++ lg00AdvFull_1_9_0_ir_w1_5 ++ lg00AdvFull_1_9_0_ir_w1_6 ++
      lg00AdvFull_1_9_0_ir_w1_7), (lg00AdvFull_1_9_0_ir_w2_0 ++ lg00AdvFull_1_9_0_ir_w2_1 ++
      lg00AdvFull_1_9_0_ir_w2_2 ++ lg00AdvFull_1_9_0_ir_w2_3 ++ lg00AdvFull_1_9_0_ir_w2_4 ++
      lg00AdvFull_1_9_0_ir_w2_5 ++ lg00AdvFull_1_9_0_ir_w2_6 ++ lg00AdvFull_1_9_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_9_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [112, 1], 269, 32⟩
  lb := ⟨[-22, -32], [49, 62], [112, 1], 269, 32⟩
  target := ⟨[-35, -51], [75, 98], [112, 1], 269, 32⟩
  scale := 133
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_9_1_ir_w0_0 ++ lg00AdvFull_1_9_1_ir_w0_1 ++ lg00AdvFull_1_9_1_ir_w0_2 ++
      lg00AdvFull_1_9_1_ir_w0_3 ++ lg00AdvFull_1_9_1_ir_w0_4 ++ lg00AdvFull_1_9_1_ir_w0_5 ++
      lg00AdvFull_1_9_1_ir_w0_6 ++ lg00AdvFull_1_9_1_ir_w0_7), (lg00AdvFull_1_9_1_ir_w1_0 ++
      lg00AdvFull_1_9_1_ir_w1_1 ++ lg00AdvFull_1_9_1_ir_w1_2 ++ lg00AdvFull_1_9_1_ir_w1_3 ++
      lg00AdvFull_1_9_1_ir_w1_4 ++ lg00AdvFull_1_9_1_ir_w1_5 ++ lg00AdvFull_1_9_1_ir_w1_6 ++
      lg00AdvFull_1_9_1_ir_w1_7), (lg00AdvFull_1_9_1_ir_w2_0 ++ lg00AdvFull_1_9_1_ir_w2_1 ++
      lg00AdvFull_1_9_1_ir_w2_2 ++ lg00AdvFull_1_9_1_ir_w2_3 ++ lg00AdvFull_1_9_1_ir_w2_4 ++
      lg00AdvFull_1_9_1_ir_w2_5 ++ lg00AdvFull_1_9_1_ir_w2_6 ++ lg00AdvFull_1_9_1_ir_w2_7)]

noncomputable def lg00AdvFull_1_13_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-39, -45], [76, 96], [113, 1], 269, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_13_0_ir_w0_0 ++ lg00AdvFull_1_13_0_ir_w0_1 ++ lg00AdvFull_1_13_0_ir_w0_2 ++
      lg00AdvFull_1_13_0_ir_w0_3 ++ lg00AdvFull_1_13_0_ir_w0_4 ++ lg00AdvFull_1_13_0_ir_w0_5 ++
      lg00AdvFull_1_13_0_ir_w0_6 ++ lg00AdvFull_1_13_0_ir_w0_7 ++ lg00AdvFull_1_13_0_ir_w0_8),
      (lg00AdvFull_1_13_0_ir_w1_0 ++ lg00AdvFull_1_13_0_ir_w1_1 ++ lg00AdvFull_1_13_0_ir_w1_2 ++
      lg00AdvFull_1_13_0_ir_w1_3 ++ lg00AdvFull_1_13_0_ir_w1_4 ++ lg00AdvFull_1_13_0_ir_w1_5 ++
      lg00AdvFull_1_13_0_ir_w1_6 ++ lg00AdvFull_1_13_0_ir_w1_7 ++ lg00AdvFull_1_13_0_ir_w1_8),
      (lg00AdvFull_1_13_0_ir_w2_0 ++ lg00AdvFull_1_13_0_ir_w2_1 ++ lg00AdvFull_1_13_0_ir_w2_2 ++
      lg00AdvFull_1_13_0_ir_w2_3 ++ lg00AdvFull_1_13_0_ir_w2_4 ++ lg00AdvFull_1_13_0_ir_w2_5 ++
      lg00AdvFull_1_13_0_ir_w2_6 ++ lg00AdvFull_1_13_0_ir_w2_7 ++ lg00AdvFull_1_13_0_ir_w2_8)]

noncomputable def lg00AdvFull_1_13_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-39, -46], [76, 98], [113, 1], 269, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_13_1_ir_w0_0 ++ lg00AdvFull_1_13_1_ir_w0_1 ++ lg00AdvFull_1_13_1_ir_w0_2 ++
      lg00AdvFull_1_13_1_ir_w0_3 ++ lg00AdvFull_1_13_1_ir_w0_4 ++ lg00AdvFull_1_13_1_ir_w0_5 ++
      lg00AdvFull_1_13_1_ir_w0_6 ++ lg00AdvFull_1_13_1_ir_w0_7 ++ lg00AdvFull_1_13_1_ir_w0_8),
      (lg00AdvFull_1_13_1_ir_w1_0 ++ lg00AdvFull_1_13_1_ir_w1_1 ++ lg00AdvFull_1_13_1_ir_w1_2 ++
      lg00AdvFull_1_13_1_ir_w1_3 ++ lg00AdvFull_1_13_1_ir_w1_4 ++ lg00AdvFull_1_13_1_ir_w1_5 ++
      lg00AdvFull_1_13_1_ir_w1_6 ++ lg00AdvFull_1_13_1_ir_w1_7 ++ lg00AdvFull_1_13_1_ir_w1_8),
      (lg00AdvFull_1_13_1_ir_w2_0 ++ lg00AdvFull_1_13_1_ir_w2_1 ++ lg00AdvFull_1_13_1_ir_w2_2 ++
      lg00AdvFull_1_13_1_ir_w2_3 ++ lg00AdvFull_1_13_1_ir_w2_4 ++ lg00AdvFull_1_13_1_ir_w2_5 ++
      lg00AdvFull_1_13_1_ir_w2_6 ++ lg00AdvFull_1_13_1_ir_w2_7 ++ lg00AdvFull_1_13_1_ir_w2_8)]

noncomputable def lg00AdvFull_0_1500_rr : PackedAdvice where
  la := ⟨[-23, -29], [47, 59], [133, 1], 241, 32⟩
  lb := ⟨[-26, -37], [53, 75], [133, 1], 241, 32⟩
  target := ⟨[-28, -38], [57, 77], [133, 1], 241, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_1500_rr_w0_0 ++ lg00AdvFull_0_1500_rr_w0_1 ++ lg00AdvFull_0_1500_rr_w0_2 ++
      lg00AdvFull_0_1500_rr_w0_3 ++ lg00AdvFull_0_1500_rr_w0_4 ++ lg00AdvFull_0_1500_rr_w0_5 ++
      lg00AdvFull_0_1500_rr_w0_6 ++ lg00AdvFull_0_1500_rr_w0_7 ++ lg00AdvFull_0_1500_rr_w0_8 ++
      lg00AdvFull_0_1500_rr_w0_9), (lg00AdvFull_0_1500_rr_w1_0 ++ lg00AdvFull_0_1500_rr_w1_1 ++
      lg00AdvFull_0_1500_rr_w1_2 ++ lg00AdvFull_0_1500_rr_w1_3 ++ lg00AdvFull_0_1500_rr_w1_4 ++
      lg00AdvFull_0_1500_rr_w1_5 ++ lg00AdvFull_0_1500_rr_w1_6 ++ lg00AdvFull_0_1500_rr_w1_7 ++
      lg00AdvFull_0_1500_rr_w1_8 ++ lg00AdvFull_0_1500_rr_w1_9), (lg00AdvFull_0_1500_rr_w2_0 ++
      lg00AdvFull_0_1500_rr_w2_1 ++ lg00AdvFull_0_1500_rr_w2_2 ++ lg00AdvFull_0_1500_rr_w2_3 ++
      lg00AdvFull_0_1500_rr_w2_4 ++ lg00AdvFull_0_1500_rr_w2_5 ++ lg00AdvFull_0_1500_rr_w2_6 ++
      lg00AdvFull_0_1500_rr_w2_7 ++ lg00AdvFull_0_1500_rr_w2_8 ++ lg00AdvFull_0_1500_rr_w2_9)]

noncomputable def lg00AdvFull_0_1501_ri : PackedAdvice where
  la := ⟨[-23, -29], [47, 59], [133, 1], 239, 32⟩
  lb := ⟨[-26, -37], [53, 75], [133, 1], 239, 32⟩
  target := ⟨[-29, -38], [59, 77], [133, 1], 239, 32⟩
  scale := 135
  outLog := 128
  rounded :=
    [(lg00AdvFull_0_1501_ri_w0_0 ++ lg00AdvFull_0_1501_ri_w0_1 ++ lg00AdvFull_0_1501_ri_w0_2 ++
      lg00AdvFull_0_1501_ri_w0_3 ++ lg00AdvFull_0_1501_ri_w0_4 ++ lg00AdvFull_0_1501_ri_w0_5 ++
      lg00AdvFull_0_1501_ri_w0_6 ++ lg00AdvFull_0_1501_ri_w0_7 ++ lg00AdvFull_0_1501_ri_w0_8 ++
      lg00AdvFull_0_1501_ri_w0_9), (lg00AdvFull_0_1501_ri_w1_0 ++ lg00AdvFull_0_1501_ri_w1_1 ++
      lg00AdvFull_0_1501_ri_w1_2 ++ lg00AdvFull_0_1501_ri_w1_3 ++ lg00AdvFull_0_1501_ri_w1_4 ++
      lg00AdvFull_0_1501_ri_w1_5 ++ lg00AdvFull_0_1501_ri_w1_6 ++ lg00AdvFull_0_1501_ri_w1_7 ++
      lg00AdvFull_0_1501_ri_w1_8 ++ lg00AdvFull_0_1501_ri_w1_9), (lg00AdvFull_0_1501_ri_w2_0 ++
      lg00AdvFull_0_1501_ri_w2_1 ++ lg00AdvFull_0_1501_ri_w2_2 ++ lg00AdvFull_0_1501_ri_w2_3 ++
      lg00AdvFull_0_1501_ri_w2_4 ++ lg00AdvFull_0_1501_ri_w2_5 ++ lg00AdvFull_0_1501_ri_w2_6 ++
      lg00AdvFull_0_1501_ri_w2_7 ++ lg00AdvFull_0_1501_ri_w2_8 ++ lg00AdvFull_0_1501_ri_w2_9)]

noncomputable def lg00AdvFull_0_1502_ri : PackedAdvice where
  la := ⟨[-23, -29], [47, 59], [133, 1], 241, 32⟩
  lb := ⟨[-26, -37], [53, 75], [133, 1], 241, 32⟩
  target := ⟨[-29, -39], [59, 79], [133, 1], 241, 32⟩
  scale := 135
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_1502_ri_w0_0 ++ lg00AdvFull_0_1502_ri_w0_1 ++ lg00AdvFull_0_1502_ri_w0_2 ++
      lg00AdvFull_0_1502_ri_w0_3 ++ lg00AdvFull_0_1502_ri_w0_4 ++ lg00AdvFull_0_1502_ri_w0_5 ++
      lg00AdvFull_0_1502_ri_w0_6 ++ lg00AdvFull_0_1502_ri_w0_7 ++ lg00AdvFull_0_1502_ri_w0_8 ++
      lg00AdvFull_0_1502_ri_w0_9), (lg00AdvFull_0_1502_ri_w1_0 ++ lg00AdvFull_0_1502_ri_w1_1 ++
      lg00AdvFull_0_1502_ri_w1_2 ++ lg00AdvFull_0_1502_ri_w1_3 ++ lg00AdvFull_0_1502_ri_w1_4 ++
      lg00AdvFull_0_1502_ri_w1_5 ++ lg00AdvFull_0_1502_ri_w1_6 ++ lg00AdvFull_0_1502_ri_w1_7 ++
      lg00AdvFull_0_1502_ri_w1_8 ++ lg00AdvFull_0_1502_ri_w1_9), (lg00AdvFull_0_1502_ri_w2_0 ++
      lg00AdvFull_0_1502_ri_w2_1 ++ lg00AdvFull_0_1502_ri_w2_2 ++ lg00AdvFull_0_1502_ri_w2_3 ++
      lg00AdvFull_0_1502_ri_w2_4 ++ lg00AdvFull_0_1502_ri_w2_5 ++ lg00AdvFull_0_1502_ri_w2_6 ++
      lg00AdvFull_0_1502_ri_w2_7 ++ lg00AdvFull_0_1502_ri_w2_8 ++ lg00AdvFull_0_1502_ri_w2_9)]

noncomputable def lg00AdvFull_0_1503_rr : PackedAdvice where
  la := ⟨[-25, -32], [51, 65], [139, 1], 243, 32⟩
  lb := ⟨[-26, -37], [53, 75], [139, 1], 243, 32⟩
  target := ⟨[-29, -39], [59, 79], [139, 1], 243, 32⟩
  scale := 135
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_1503_rr_w0_0 ++ lg00AdvFull_0_1503_rr_w0_1 ++ lg00AdvFull_0_1503_rr_w0_2 ++
      lg00AdvFull_0_1503_rr_w0_3 ++ lg00AdvFull_0_1503_rr_w0_4 ++ lg00AdvFull_0_1503_rr_w0_5 ++
      lg00AdvFull_0_1503_rr_w0_6 ++ lg00AdvFull_0_1503_rr_w0_7 ++ lg00AdvFull_0_1503_rr_w0_8 ++
      lg00AdvFull_0_1503_rr_w0_9), (lg00AdvFull_0_1503_rr_w1_0 ++ lg00AdvFull_0_1503_rr_w1_1 ++
      lg00AdvFull_0_1503_rr_w1_2 ++ lg00AdvFull_0_1503_rr_w1_3 ++ lg00AdvFull_0_1503_rr_w1_4 ++
      lg00AdvFull_0_1503_rr_w1_5 ++ lg00AdvFull_0_1503_rr_w1_6 ++ lg00AdvFull_0_1503_rr_w1_7 ++
      lg00AdvFull_0_1503_rr_w1_8 ++ lg00AdvFull_0_1503_rr_w1_9), (lg00AdvFull_0_1503_rr_w2_0 ++
      lg00AdvFull_0_1503_rr_w2_1 ++ lg00AdvFull_0_1503_rr_w2_2 ++ lg00AdvFull_0_1503_rr_w2_3 ++
      lg00AdvFull_0_1503_rr_w2_4 ++ lg00AdvFull_0_1503_rr_w2_5 ++ lg00AdvFull_0_1503_rr_w2_6 ++
      lg00AdvFull_0_1503_rr_w2_7 ++ lg00AdvFull_0_1503_rr_w2_8 ++ lg00AdvFull_0_1503_rr_w2_9)]

noncomputable def lg00AdvFull_0_1504_rr : PackedAdvice where
  la := ⟨[-24, -29], [49, 59], [133, 1], 245, 32⟩
  lb := ⟨[-26, -37], [53, 75], [133, 1], 245, 32⟩
  target := ⟨[-29, -40], [59, 81], [133, 1], 245, 32⟩
  scale := 134
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_1504_rr_w0_0 ++ lg00AdvFull_0_1504_rr_w0_1 ++ lg00AdvFull_0_1504_rr_w0_2 ++
      lg00AdvFull_0_1504_rr_w0_3 ++ lg00AdvFull_0_1504_rr_w0_4 ++ lg00AdvFull_0_1504_rr_w0_5 ++
      lg00AdvFull_0_1504_rr_w0_6 ++ lg00AdvFull_0_1504_rr_w0_7 ++ lg00AdvFull_0_1504_rr_w0_8 ++
      lg00AdvFull_0_1504_rr_w0_9), (lg00AdvFull_0_1504_rr_w1_0 ++ lg00AdvFull_0_1504_rr_w1_1 ++
      lg00AdvFull_0_1504_rr_w1_2 ++ lg00AdvFull_0_1504_rr_w1_3 ++ lg00AdvFull_0_1504_rr_w1_4 ++
      lg00AdvFull_0_1504_rr_w1_5 ++ lg00AdvFull_0_1504_rr_w1_6 ++ lg00AdvFull_0_1504_rr_w1_7 ++
      lg00AdvFull_0_1504_rr_w1_8 ++ lg00AdvFull_0_1504_rr_w1_9), (lg00AdvFull_0_1504_rr_w2_0 ++
      lg00AdvFull_0_1504_rr_w2_1 ++ lg00AdvFull_0_1504_rr_w2_2 ++ lg00AdvFull_0_1504_rr_w2_3 ++
      lg00AdvFull_0_1504_rr_w2_4 ++ lg00AdvFull_0_1504_rr_w2_5 ++ lg00AdvFull_0_1504_rr_w2_6 ++
      lg00AdvFull_0_1504_rr_w2_7 ++ lg00AdvFull_0_1504_rr_w2_8 ++ lg00AdvFull_0_1504_rr_w2_9)]

noncomputable def lg00AdvFull_0_1650_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 252, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 252, 32⟩
  target := ⟨[-26, -30], [53, 61], [101, 1], 252, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_1650_rr_w0_0 ++ lg00AdvFull_0_1650_rr_w0_1 ++ lg00AdvFull_0_1650_rr_w0_2 ++
      lg00AdvFull_0_1650_rr_w0_3 ++ lg00AdvFull_0_1650_rr_w0_4 ++ lg00AdvFull_0_1650_rr_w0_5 ++
      lg00AdvFull_0_1650_rr_w0_6 ++ lg00AdvFull_0_1650_rr_w0_7), (lg00AdvFull_0_1650_rr_w1_0 ++
      lg00AdvFull_0_1650_rr_w1_1 ++ lg00AdvFull_0_1650_rr_w1_2 ++ lg00AdvFull_0_1650_rr_w1_3 ++
      lg00AdvFull_0_1650_rr_w1_4 ++ lg00AdvFull_0_1650_rr_w1_5 ++ lg00AdvFull_0_1650_rr_w1_6 ++
      lg00AdvFull_0_1650_rr_w1_7), (lg00AdvFull_0_1650_rr_w2_0 ++ lg00AdvFull_0_1650_rr_w2_1 ++
      lg00AdvFull_0_1650_rr_w2_2 ++ lg00AdvFull_0_1650_rr_w2_3 ++ lg00AdvFull_0_1650_rr_w2_4 ++
      lg00AdvFull_0_1650_rr_w2_5 ++ lg00AdvFull_0_1650_rr_w2_6 ++ lg00AdvFull_0_1650_rr_w2_7)]

noncomputable def lg00AdvFull_1_19_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [98, 1], 266, 32⟩
  lb := ⟨[-21, -21], [43, 48], [98, 1], 266, 32⟩
  target := ⟨[-33, -36], [68, 77], [98, 1], 266, 32⟩
  scale := 135
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_19_0_ir_w0_0 ++ lg00AdvFull_1_19_0_ir_w0_1 ++ lg00AdvFull_1_19_0_ir_w0_2 ++
      lg00AdvFull_1_19_0_ir_w0_3 ++ lg00AdvFull_1_19_0_ir_w0_4 ++ lg00AdvFull_1_19_0_ir_w0_5 ++
      lg00AdvFull_1_19_0_ir_w0_6), (lg00AdvFull_1_19_0_ir_w1_0 ++ lg00AdvFull_1_19_0_ir_w1_1 ++
      lg00AdvFull_1_19_0_ir_w1_2 ++ lg00AdvFull_1_19_0_ir_w1_3 ++ lg00AdvFull_1_19_0_ir_w1_4 ++
      lg00AdvFull_1_19_0_ir_w1_5 ++ lg00AdvFull_1_19_0_ir_w1_6), (lg00AdvFull_1_19_0_ir_w2_0 ++
      lg00AdvFull_1_19_0_ir_w2_1 ++ lg00AdvFull_1_19_0_ir_w2_2 ++ lg00AdvFull_1_19_0_ir_w2_3 ++
      lg00AdvFull_1_19_0_ir_w2_4 ++ lg00AdvFull_1_19_0_ir_w2_5 ++ lg00AdvFull_1_19_0_ir_w2_6)]

noncomputable def lg00AdvFull_1_19_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [98, 1], 266, 32⟩
  lb := ⟨[-21, -21], [43, 48], [98, 1], 266, 32⟩
  target := ⟨[-33, -36], [67, 77], [98, 1], 266, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_19_1_ir_w0_0 ++ lg00AdvFull_1_19_1_ir_w0_1 ++ lg00AdvFull_1_19_1_ir_w0_2 ++
      lg00AdvFull_1_19_1_ir_w0_3 ++ lg00AdvFull_1_19_1_ir_w0_4 ++ lg00AdvFull_1_19_1_ir_w0_5 ++
      lg00AdvFull_1_19_1_ir_w0_6), (lg00AdvFull_1_19_1_ir_w1_0 ++ lg00AdvFull_1_19_1_ir_w1_1 ++
      lg00AdvFull_1_19_1_ir_w1_2 ++ lg00AdvFull_1_19_1_ir_w1_3 ++ lg00AdvFull_1_19_1_ir_w1_4 ++
      lg00AdvFull_1_19_1_ir_w1_5 ++ lg00AdvFull_1_19_1_ir_w1_6), (lg00AdvFull_1_19_1_ir_w2_0 ++
      lg00AdvFull_1_19_1_ir_w2_1 ++ lg00AdvFull_1_19_1_ir_w2_2 ++ lg00AdvFull_1_19_1_ir_w2_3 ++
      lg00AdvFull_1_19_1_ir_w2_4 ++ lg00AdvFull_1_19_1_ir_w2_5 ++ lg00AdvFull_1_19_1_ir_w2_6)]

noncomputable def lg00AdvFull_0_1729_rr : PackedAdvice where
  la := ⟨[-26, -29], [53, 59], [111, 1], 241, 32⟩
  lb := ⟨[-25, -26], [51, 53], [111, 1], 241, 32⟩
  target := ⟨[-26, -28], [53, 57], [111, 1], 241, 32⟩
  scale := 135
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_1729_rr_w0_0 ++ lg00AdvFull_0_1729_rr_w0_1 ++ lg00AdvFull_0_1729_rr_w0_2 ++
      lg00AdvFull_0_1729_rr_w0_3 ++ lg00AdvFull_0_1729_rr_w0_4 ++ lg00AdvFull_0_1729_rr_w0_5 ++
      lg00AdvFull_0_1729_rr_w0_6 ++ lg00AdvFull_0_1729_rr_w0_7), (lg00AdvFull_0_1729_rr_w1_0 ++
      lg00AdvFull_0_1729_rr_w1_1 ++ lg00AdvFull_0_1729_rr_w1_2 ++ lg00AdvFull_0_1729_rr_w1_3 ++
      lg00AdvFull_0_1729_rr_w1_4 ++ lg00AdvFull_0_1729_rr_w1_5 ++ lg00AdvFull_0_1729_rr_w1_6 ++
      lg00AdvFull_0_1729_rr_w1_7), (lg00AdvFull_0_1729_rr_w2_0 ++ lg00AdvFull_0_1729_rr_w2_1 ++
      lg00AdvFull_0_1729_rr_w2_2 ++ lg00AdvFull_0_1729_rr_w2_3 ++ lg00AdvFull_0_1729_rr_w2_4 ++
      lg00AdvFull_0_1729_rr_w2_5 ++ lg00AdvFull_0_1729_rr_w2_6 ++ lg00AdvFull_0_1729_rr_w2_7)]

noncomputable def lg00AdvFull_0_1730_ri : PackedAdvice where
  la := ⟨[-26, -29], [53, 59], [111, 1], 240, 32⟩
  lb := ⟨[-25, -26], [51, 53], [111, 1], 240, 32⟩
  target := ⟨[-27, -28], [55, 57], [111, 1], 240, 32⟩
  scale := 135
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_1730_ri_w0_0 ++ lg00AdvFull_0_1730_ri_w0_1 ++ lg00AdvFull_0_1730_ri_w0_2 ++
      lg00AdvFull_0_1730_ri_w0_3 ++ lg00AdvFull_0_1730_ri_w0_4 ++ lg00AdvFull_0_1730_ri_w0_5 ++
      lg00AdvFull_0_1730_ri_w0_6 ++ lg00AdvFull_0_1730_ri_w0_7), (lg00AdvFull_0_1730_ri_w1_0 ++
      lg00AdvFull_0_1730_ri_w1_1 ++ lg00AdvFull_0_1730_ri_w1_2 ++ lg00AdvFull_0_1730_ri_w1_3 ++
      lg00AdvFull_0_1730_ri_w1_4 ++ lg00AdvFull_0_1730_ri_w1_5 ++ lg00AdvFull_0_1730_ri_w1_6 ++
      lg00AdvFull_0_1730_ri_w1_7), (lg00AdvFull_0_1730_ri_w2_0 ++ lg00AdvFull_0_1730_ri_w2_1 ++
      lg00AdvFull_0_1730_ri_w2_2 ++ lg00AdvFull_0_1730_ri_w2_3 ++ lg00AdvFull_0_1730_ri_w2_4 ++
      lg00AdvFull_0_1730_ri_w2_5 ++ lg00AdvFull_0_1730_ri_w2_6 ++ lg00AdvFull_0_1730_ri_w2_7)]

noncomputable def lg00AdvFull_0_1731_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [103, 1], 245, 32⟩
  lb := ⟨[-25, -26], [51, 53], [103, 1], 245, 32⟩
  target := ⟨[-27, -28], [55, 57], [103, 1], 245, 32⟩
  scale := 135
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_1731_rr_w0_0 ++ lg00AdvFull_0_1731_rr_w0_1 ++ lg00AdvFull_0_1731_rr_w0_2 ++
      lg00AdvFull_0_1731_rr_w0_3 ++ lg00AdvFull_0_1731_rr_w0_4 ++ lg00AdvFull_0_1731_rr_w0_5 ++
      lg00AdvFull_0_1731_rr_w0_6 ++ lg00AdvFull_0_1731_rr_w0_7), (lg00AdvFull_0_1731_rr_w1_0 ++
      lg00AdvFull_0_1731_rr_w1_1 ++ lg00AdvFull_0_1731_rr_w1_2 ++ lg00AdvFull_0_1731_rr_w1_3 ++
      lg00AdvFull_0_1731_rr_w1_4 ++ lg00AdvFull_0_1731_rr_w1_5 ++ lg00AdvFull_0_1731_rr_w1_6 ++
      lg00AdvFull_0_1731_rr_w1_7), (lg00AdvFull_0_1731_rr_w2_0 ++ lg00AdvFull_0_1731_rr_w2_1 ++
      lg00AdvFull_0_1731_rr_w2_2 ++ lg00AdvFull_0_1731_rr_w2_3 ++ lg00AdvFull_0_1731_rr_w2_4 ++
      lg00AdvFull_0_1731_rr_w2_5 ++ lg00AdvFull_0_1731_rr_w2_6 ++ lg00AdvFull_0_1731_rr_w2_7)]

noncomputable def lg00AdvFull_0_1763_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 252, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 252, 32⟩
  target := ⟨[-26, -30], [53, 61], [101, 1], 252, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_1763_rr_w0_0 ++ lg00AdvFull_0_1763_rr_w0_1 ++ lg00AdvFull_0_1763_rr_w0_2 ++
      lg00AdvFull_0_1763_rr_w0_3 ++ lg00AdvFull_0_1763_rr_w0_4 ++ lg00AdvFull_0_1763_rr_w0_5 ++
      lg00AdvFull_0_1763_rr_w0_6 ++ lg00AdvFull_0_1763_rr_w0_7), (lg00AdvFull_0_1763_rr_w1_0 ++
      lg00AdvFull_0_1763_rr_w1_1 ++ lg00AdvFull_0_1763_rr_w1_2 ++ lg00AdvFull_0_1763_rr_w1_3 ++
      lg00AdvFull_0_1763_rr_w1_4 ++ lg00AdvFull_0_1763_rr_w1_5 ++ lg00AdvFull_0_1763_rr_w1_6 ++
      lg00AdvFull_0_1763_rr_w1_7), (lg00AdvFull_0_1763_rr_w2_0 ++ lg00AdvFull_0_1763_rr_w2_1 ++
      lg00AdvFull_0_1763_rr_w2_2 ++ lg00AdvFull_0_1763_rr_w2_3 ++ lg00AdvFull_0_1763_rr_w2_4 ++
      lg00AdvFull_0_1763_rr_w2_5 ++ lg00AdvFull_0_1763_rr_w2_6 ++ lg00AdvFull_0_1763_rr_w2_7)]

noncomputable def lg00AdvFull_0_1777_rr : PackedAdvice where
  la := ⟨[-26, -29], [53, 59], [109, 1], 241, 32⟩
  lb := ⟨[-20, -25], [41, 51], [109, 1], 241, 32⟩
  target := ⟨[-25, -29], [50, 59], [109, 1], 241, 32⟩
  scale := 135
  outLog := 131
  rounded :=
    [(lg00AdvFull_0_1777_rr_w0_0 ++ lg00AdvFull_0_1777_rr_w0_1 ++ lg00AdvFull_0_1777_rr_w0_2 ++
      lg00AdvFull_0_1777_rr_w0_3 ++ lg00AdvFull_0_1777_rr_w0_4 ++ lg00AdvFull_0_1777_rr_w0_5 ++
      lg00AdvFull_0_1777_rr_w0_6 ++ lg00AdvFull_0_1777_rr_w0_7), (lg00AdvFull_0_1777_rr_w1_0 ++
      lg00AdvFull_0_1777_rr_w1_1 ++ lg00AdvFull_0_1777_rr_w1_2 ++ lg00AdvFull_0_1777_rr_w1_3 ++
      lg00AdvFull_0_1777_rr_w1_4 ++ lg00AdvFull_0_1777_rr_w1_5 ++ lg00AdvFull_0_1777_rr_w1_6 ++
      lg00AdvFull_0_1777_rr_w1_7), (lg00AdvFull_0_1777_rr_w2_0 ++ lg00AdvFull_0_1777_rr_w2_1 ++
      lg00AdvFull_0_1777_rr_w2_2 ++ lg00AdvFull_0_1777_rr_w2_3 ++ lg00AdvFull_0_1777_rr_w2_4 ++
      lg00AdvFull_0_1777_rr_w2_5 ++ lg00AdvFull_0_1777_rr_w2_6 ++ lg00AdvFull_0_1777_rr_w2_7)]

noncomputable def lg00AdvFull_0_1778_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 245, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 245, 32⟩
  target := ⟨[-25, -29], [50, 59], [101, 1], 245, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_1778_rr_w0_0 ++ lg00AdvFull_0_1778_rr_w0_1 ++ lg00AdvFull_0_1778_rr_w0_2 ++
      lg00AdvFull_0_1778_rr_w0_3 ++ lg00AdvFull_0_1778_rr_w0_4 ++ lg00AdvFull_0_1778_rr_w0_5 ++
      lg00AdvFull_0_1778_rr_w0_6 ++ lg00AdvFull_0_1778_rr_w0_7), (lg00AdvFull_0_1778_rr_w1_0 ++
      lg00AdvFull_0_1778_rr_w1_1 ++ lg00AdvFull_0_1778_rr_w1_2 ++ lg00AdvFull_0_1778_rr_w1_3 ++
      lg00AdvFull_0_1778_rr_w1_4 ++ lg00AdvFull_0_1778_rr_w1_5 ++ lg00AdvFull_0_1778_rr_w1_6 ++
      lg00AdvFull_0_1778_rr_w1_7), (lg00AdvFull_0_1778_rr_w2_0 ++ lg00AdvFull_0_1778_rr_w2_1 ++
      lg00AdvFull_0_1778_rr_w2_2 ++ lg00AdvFull_0_1778_rr_w2_3 ++ lg00AdvFull_0_1778_rr_w2_4 ++
      lg00AdvFull_0_1778_rr_w2_5 ++ lg00AdvFull_0_1778_rr_w2_6 ++ lg00AdvFull_0_1778_rr_w2_7)]

noncomputable def lg00AdvFull_1_18_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 267, 32⟩
  lb := ⟨[-23, -30], [48, 60], [110, 1], 267, 32⟩
  target := ⟨[-35, -48], [73, 95], [110, 1], 267, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_18_0_ir_w0_0 ++ lg00AdvFull_1_18_0_ir_w0_1 ++ lg00AdvFull_1_18_0_ir_w0_2 ++
      lg00AdvFull_1_18_0_ir_w0_3 ++ lg00AdvFull_1_18_0_ir_w0_4 ++ lg00AdvFull_1_18_0_ir_w0_5 ++
      lg00AdvFull_1_18_0_ir_w0_6 ++ lg00AdvFull_1_18_0_ir_w0_7), (lg00AdvFull_1_18_0_ir_w1_0 ++
      lg00AdvFull_1_18_0_ir_w1_1 ++ lg00AdvFull_1_18_0_ir_w1_2 ++ lg00AdvFull_1_18_0_ir_w1_3 ++
      lg00AdvFull_1_18_0_ir_w1_4 ++ lg00AdvFull_1_18_0_ir_w1_5 ++ lg00AdvFull_1_18_0_ir_w1_6 ++
      lg00AdvFull_1_18_0_ir_w1_7), (lg00AdvFull_1_18_0_ir_w2_0 ++ lg00AdvFull_1_18_0_ir_w2_1 ++
      lg00AdvFull_1_18_0_ir_w2_2 ++ lg00AdvFull_1_18_0_ir_w2_3 ++ lg00AdvFull_1_18_0_ir_w2_4 ++
      lg00AdvFull_1_18_0_ir_w2_5 ++ lg00AdvFull_1_18_0_ir_w2_6 ++ lg00AdvFull_1_18_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_18_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 267, 32⟩
  lb := ⟨[-23, -30], [48, 60], [110, 1], 267, 32⟩
  target := ⟨[-35, -48], [73, 95], [110, 1], 267, 32⟩
  scale := 134
  outLog := 131
  rounded :=
    [(lg00AdvFull_1_18_1_ir_w0_0 ++ lg00AdvFull_1_18_1_ir_w0_1 ++ lg00AdvFull_1_18_1_ir_w0_2 ++
      lg00AdvFull_1_18_1_ir_w0_3 ++ lg00AdvFull_1_18_1_ir_w0_4 ++ lg00AdvFull_1_18_1_ir_w0_5 ++
      lg00AdvFull_1_18_1_ir_w0_6 ++ lg00AdvFull_1_18_1_ir_w0_7), (lg00AdvFull_1_18_1_ir_w1_0 ++
      lg00AdvFull_1_18_1_ir_w1_1 ++ lg00AdvFull_1_18_1_ir_w1_2 ++ lg00AdvFull_1_18_1_ir_w1_3 ++
      lg00AdvFull_1_18_1_ir_w1_4 ++ lg00AdvFull_1_18_1_ir_w1_5 ++ lg00AdvFull_1_18_1_ir_w1_6 ++
      lg00AdvFull_1_18_1_ir_w1_7), (lg00AdvFull_1_18_1_ir_w2_0 ++ lg00AdvFull_1_18_1_ir_w2_1 ++
      lg00AdvFull_1_18_1_ir_w2_2 ++ lg00AdvFull_1_18_1_ir_w2_3 ++ lg00AdvFull_1_18_1_ir_w2_4 ++
      lg00AdvFull_1_18_1_ir_w2_5 ++ lg00AdvFull_1_18_1_ir_w2_6 ++ lg00AdvFull_1_18_1_ir_w2_7)]

noncomputable def lg00AdvFull_1_20_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [111, 1], 268, 32⟩
  lb := ⟨[-24, -29], [48, 61], [111, 1], 268, 32⟩
  target := ⟨[-38, -45], [75, 95], [111, 1], 268, 32⟩
  scale := 134
  outLog := 130
  rounded :=
    [(lg00AdvFull_1_20_0_ir_w0_0 ++ lg00AdvFull_1_20_0_ir_w0_1 ++ lg00AdvFull_1_20_0_ir_w0_2 ++
      lg00AdvFull_1_20_0_ir_w0_3 ++ lg00AdvFull_1_20_0_ir_w0_4 ++ lg00AdvFull_1_20_0_ir_w0_5 ++
      lg00AdvFull_1_20_0_ir_w0_6 ++ lg00AdvFull_1_20_0_ir_w0_7), (lg00AdvFull_1_20_0_ir_w1_0 ++
      lg00AdvFull_1_20_0_ir_w1_1 ++ lg00AdvFull_1_20_0_ir_w1_2 ++ lg00AdvFull_1_20_0_ir_w1_3 ++
      lg00AdvFull_1_20_0_ir_w1_4 ++ lg00AdvFull_1_20_0_ir_w1_5 ++ lg00AdvFull_1_20_0_ir_w1_6 ++
      lg00AdvFull_1_20_0_ir_w1_7), (lg00AdvFull_1_20_0_ir_w2_0 ++ lg00AdvFull_1_20_0_ir_w2_1 ++
      lg00AdvFull_1_20_0_ir_w2_2 ++ lg00AdvFull_1_20_0_ir_w2_3 ++ lg00AdvFull_1_20_0_ir_w2_4 ++
      lg00AdvFull_1_20_0_ir_w2_5 ++ lg00AdvFull_1_20_0_ir_w2_6 ++ lg00AdvFull_1_20_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_20_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [111, 1], 268, 32⟩
  lb := ⟨[-24, -29], [48, 61], [111, 1], 268, 32⟩
  target := ⟨[-38, -45], [74, 95], [111, 1], 268, 32⟩
  scale := 133
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_20_1_ir_w0_0 ++ lg00AdvFull_1_20_1_ir_w0_1 ++ lg00AdvFull_1_20_1_ir_w0_2 ++
      lg00AdvFull_1_20_1_ir_w0_3 ++ lg00AdvFull_1_20_1_ir_w0_4 ++ lg00AdvFull_1_20_1_ir_w0_5 ++
      lg00AdvFull_1_20_1_ir_w0_6 ++ lg00AdvFull_1_20_1_ir_w0_7), (lg00AdvFull_1_20_1_ir_w1_0 ++
      lg00AdvFull_1_20_1_ir_w1_1 ++ lg00AdvFull_1_20_1_ir_w1_2 ++ lg00AdvFull_1_20_1_ir_w1_3 ++
      lg00AdvFull_1_20_1_ir_w1_4 ++ lg00AdvFull_1_20_1_ir_w1_5 ++ lg00AdvFull_1_20_1_ir_w1_6 ++
      lg00AdvFull_1_20_1_ir_w1_7), (lg00AdvFull_1_20_1_ir_w2_0 ++ lg00AdvFull_1_20_1_ir_w2_1 ++
      lg00AdvFull_1_20_1_ir_w2_2 ++ lg00AdvFull_1_20_1_ir_w2_3 ++ lg00AdvFull_1_20_1_ir_w2_4 ++
      lg00AdvFull_1_20_1_ir_w2_5 ++ lg00AdvFull_1_20_1_ir_w2_6 ++ lg00AdvFull_1_20_1_ir_w2_7)]

noncomputable def lg00AdvFull_0_2428_rr : PackedAdvice where
  la := ⟨[-24, -28], [48, 57], [123, 1], 239, 32⟩
  lb := ⟨[-27, -33], [55, 67], [123, 1], 239, 32⟩
  target := ⟨[-27, -36], [55, 73], [123, 1], 239, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_2428_rr_w0_0 ++ lg00AdvFull_0_2428_rr_w0_1 ++ lg00AdvFull_0_2428_rr_w0_2 ++
      lg00AdvFull_0_2428_rr_w0_3 ++ lg00AdvFull_0_2428_rr_w0_4 ++ lg00AdvFull_0_2428_rr_w0_5 ++
      lg00AdvFull_0_2428_rr_w0_6 ++ lg00AdvFull_0_2428_rr_w0_7 ++ lg00AdvFull_0_2428_rr_w0_8),
      (lg00AdvFull_0_2428_rr_w1_0 ++ lg00AdvFull_0_2428_rr_w1_1 ++ lg00AdvFull_0_2428_rr_w1_2 ++
      lg00AdvFull_0_2428_rr_w1_3 ++ lg00AdvFull_0_2428_rr_w1_4 ++ lg00AdvFull_0_2428_rr_w1_5 ++
      lg00AdvFull_0_2428_rr_w1_6 ++ lg00AdvFull_0_2428_rr_w1_7 ++ lg00AdvFull_0_2428_rr_w1_8),
      (lg00AdvFull_0_2428_rr_w2_0 ++ lg00AdvFull_0_2428_rr_w2_1 ++ lg00AdvFull_0_2428_rr_w2_2 ++
      lg00AdvFull_0_2428_rr_w2_3 ++ lg00AdvFull_0_2428_rr_w2_4 ++ lg00AdvFull_0_2428_rr_w2_5 ++
      lg00AdvFull_0_2428_rr_w2_6 ++ lg00AdvFull_0_2428_rr_w2_7 ++ lg00AdvFull_0_2428_rr_w2_8)]

noncomputable def lg00AdvFull_0_2429_ri : PackedAdvice where
  la := ⟨[-24, -28], [48, 57], [123, 1], 237, 32⟩
  lb := ⟨[-27, -33], [55, 67], [123, 1], 237, 32⟩
  target := ⟨[-28, -35], [57, 71], [123, 1], 237, 32⟩
  scale := 135
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_2429_ri_w0_0 ++ lg00AdvFull_0_2429_ri_w0_1 ++ lg00AdvFull_0_2429_ri_w0_2 ++
      lg00AdvFull_0_2429_ri_w0_3 ++ lg00AdvFull_0_2429_ri_w0_4 ++ lg00AdvFull_0_2429_ri_w0_5 ++
      lg00AdvFull_0_2429_ri_w0_6 ++ lg00AdvFull_0_2429_ri_w0_7 ++ lg00AdvFull_0_2429_ri_w0_8),
      (lg00AdvFull_0_2429_ri_w1_0 ++ lg00AdvFull_0_2429_ri_w1_1 ++ lg00AdvFull_0_2429_ri_w1_2 ++
      lg00AdvFull_0_2429_ri_w1_3 ++ lg00AdvFull_0_2429_ri_w1_4 ++ lg00AdvFull_0_2429_ri_w1_5 ++
      lg00AdvFull_0_2429_ri_w1_6 ++ lg00AdvFull_0_2429_ri_w1_7 ++ lg00AdvFull_0_2429_ri_w1_8),
      (lg00AdvFull_0_2429_ri_w2_0 ++ lg00AdvFull_0_2429_ri_w2_1 ++ lg00AdvFull_0_2429_ri_w2_2 ++
      lg00AdvFull_0_2429_ri_w2_3 ++ lg00AdvFull_0_2429_ri_w2_4 ++ lg00AdvFull_0_2429_ri_w2_5 ++
      lg00AdvFull_0_2429_ri_w2_6 ++ lg00AdvFull_0_2429_ri_w2_7 ++ lg00AdvFull_0_2429_ri_w2_8)]

noncomputable def lg00AdvFull_0_2430_ri : PackedAdvice where
  la := ⟨[-24, -28], [48, 57], [123, 1], 238, 32⟩
  lb := ⟨[-27, -33], [55, 67], [123, 1], 238, 32⟩
  target := ⟨[-28, -37], [57, 75], [123, 1], 238, 32⟩
  scale := 135
  outLog := 128
  rounded :=
    [(lg00AdvFull_0_2430_ri_w0_0 ++ lg00AdvFull_0_2430_ri_w0_1 ++ lg00AdvFull_0_2430_ri_w0_2 ++
      lg00AdvFull_0_2430_ri_w0_3 ++ lg00AdvFull_0_2430_ri_w0_4 ++ lg00AdvFull_0_2430_ri_w0_5 ++
      lg00AdvFull_0_2430_ri_w0_6 ++ lg00AdvFull_0_2430_ri_w0_7 ++ lg00AdvFull_0_2430_ri_w0_8),
      (lg00AdvFull_0_2430_ri_w1_0 ++ lg00AdvFull_0_2430_ri_w1_1 ++ lg00AdvFull_0_2430_ri_w1_2 ++
      lg00AdvFull_0_2430_ri_w1_3 ++ lg00AdvFull_0_2430_ri_w1_4 ++ lg00AdvFull_0_2430_ri_w1_5 ++
      lg00AdvFull_0_2430_ri_w1_6 ++ lg00AdvFull_0_2430_ri_w1_7 ++ lg00AdvFull_0_2430_ri_w1_8),
      (lg00AdvFull_0_2430_ri_w2_0 ++ lg00AdvFull_0_2430_ri_w2_1 ++ lg00AdvFull_0_2430_ri_w2_2 ++
      lg00AdvFull_0_2430_ri_w2_3 ++ lg00AdvFull_0_2430_ri_w2_4 ++ lg00AdvFull_0_2430_ri_w2_5 ++
      lg00AdvFull_0_2430_ri_w2_6 ++ lg00AdvFull_0_2430_ri_w2_7 ++ lg00AdvFull_0_2430_ri_w2_8)]

noncomputable def lg00AdvFull_0_2431_rr : PackedAdvice where
  la := ⟨[-24, -29], [49, 59], [125, 1], 242, 32⟩
  lb := ⟨[-27, -33], [55, 67], [125, 1], 242, 32⟩
  target := ⟨[-28, -37], [57, 75], [125, 1], 242, 32⟩
  scale := 135
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_2431_rr_w0_0 ++ lg00AdvFull_0_2431_rr_w0_1 ++ lg00AdvFull_0_2431_rr_w0_2 ++
      lg00AdvFull_0_2431_rr_w0_3 ++ lg00AdvFull_0_2431_rr_w0_4 ++ lg00AdvFull_0_2431_rr_w0_5 ++
      lg00AdvFull_0_2431_rr_w0_6 ++ lg00AdvFull_0_2431_rr_w0_7 ++ lg00AdvFull_0_2431_rr_w0_8),
      (lg00AdvFull_0_2431_rr_w1_0 ++ lg00AdvFull_0_2431_rr_w1_1 ++ lg00AdvFull_0_2431_rr_w1_2 ++
      lg00AdvFull_0_2431_rr_w1_3 ++ lg00AdvFull_0_2431_rr_w1_4 ++ lg00AdvFull_0_2431_rr_w1_5 ++
      lg00AdvFull_0_2431_rr_w1_6 ++ lg00AdvFull_0_2431_rr_w1_7 ++ lg00AdvFull_0_2431_rr_w1_8),
      (lg00AdvFull_0_2431_rr_w2_0 ++ lg00AdvFull_0_2431_rr_w2_1 ++ lg00AdvFull_0_2431_rr_w2_2 ++
      lg00AdvFull_0_2431_rr_w2_3 ++ lg00AdvFull_0_2431_rr_w2_4 ++ lg00AdvFull_0_2431_rr_w2_5 ++
      lg00AdvFull_0_2431_rr_w2_6 ++ lg00AdvFull_0_2431_rr_w2_7 ++ lg00AdvFull_0_2431_rr_w2_8)]

noncomputable def lg00AdvFull_0_2432_rr : PackedAdvice where
  la := ⟨[-25, -29], [52, 59], [125, 1], 242, 32⟩
  lb := ⟨[-27, -33], [55, 67], [125, 1], 242, 32⟩
  target := ⟨[-28, -36], [57, 73], [125, 1], 242, 32⟩
  scale := 135
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_2432_rr_w0_0 ++ lg00AdvFull_0_2432_rr_w0_1 ++ lg00AdvFull_0_2432_rr_w0_2 ++
      lg00AdvFull_0_2432_rr_w0_3 ++ lg00AdvFull_0_2432_rr_w0_4 ++ lg00AdvFull_0_2432_rr_w0_5 ++
      lg00AdvFull_0_2432_rr_w0_6 ++ lg00AdvFull_0_2432_rr_w0_7 ++ lg00AdvFull_0_2432_rr_w0_8),
      (lg00AdvFull_0_2432_rr_w1_0 ++ lg00AdvFull_0_2432_rr_w1_1 ++ lg00AdvFull_0_2432_rr_w1_2 ++
      lg00AdvFull_0_2432_rr_w1_3 ++ lg00AdvFull_0_2432_rr_w1_4 ++ lg00AdvFull_0_2432_rr_w1_5 ++
      lg00AdvFull_0_2432_rr_w1_6 ++ lg00AdvFull_0_2432_rr_w1_7 ++ lg00AdvFull_0_2432_rr_w1_8),
      (lg00AdvFull_0_2432_rr_w2_0 ++ lg00AdvFull_0_2432_rr_w2_1 ++ lg00AdvFull_0_2432_rr_w2_2 ++
      lg00AdvFull_0_2432_rr_w2_3 ++ lg00AdvFull_0_2432_rr_w2_4 ++ lg00AdvFull_0_2432_rr_w2_5 ++
      lg00AdvFull_0_2432_rr_w2_6 ++ lg00AdvFull_0_2432_rr_w2_7 ++ lg00AdvFull_0_2432_rr_w2_8)]

noncomputable def lg00AdvFull_0_2578_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 252, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 252, 32⟩
  target := ⟨[-26, -30], [53, 61], [101, 1], 252, 32⟩
  scale := 135
  outLog := 132
  rounded :=
    [(lg00AdvFull_0_2578_rr_w0_0 ++ lg00AdvFull_0_2578_rr_w0_1 ++ lg00AdvFull_0_2578_rr_w0_2 ++
      lg00AdvFull_0_2578_rr_w0_3 ++ lg00AdvFull_0_2578_rr_w0_4 ++ lg00AdvFull_0_2578_rr_w0_5 ++
      lg00AdvFull_0_2578_rr_w0_6 ++ lg00AdvFull_0_2578_rr_w0_7), (lg00AdvFull_0_2578_rr_w1_0 ++
      lg00AdvFull_0_2578_rr_w1_1 ++ lg00AdvFull_0_2578_rr_w1_2 ++ lg00AdvFull_0_2578_rr_w1_3 ++
      lg00AdvFull_0_2578_rr_w1_4 ++ lg00AdvFull_0_2578_rr_w1_5 ++ lg00AdvFull_0_2578_rr_w1_6 ++
      lg00AdvFull_0_2578_rr_w1_7), (lg00AdvFull_0_2578_rr_w2_0 ++ lg00AdvFull_0_2578_rr_w2_1 ++
      lg00AdvFull_0_2578_rr_w2_2 ++ lg00AdvFull_0_2578_rr_w2_3 ++ lg00AdvFull_0_2578_rr_w2_4 ++
      lg00AdvFull_0_2578_rr_w2_5 ++ lg00AdvFull_0_2578_rr_w2_6 ++ lg00AdvFull_0_2578_rr_w2_7)]

noncomputable def lg00AdvFull_0_2585_rr : PackedAdvice where
  la := ⟨[-26, -29], [53, 59], [109, 1], 242, 32⟩
  lb := ⟨[-20, -25], [41, 51], [109, 1], 242, 32⟩
  target := ⟨[-25, -28], [51, 57], [109, 1], 242, 32⟩
  scale := 136
  outLog := 129
  rounded :=
    [(lg00AdvFull_0_2585_rr_w0_0 ++ lg00AdvFull_0_2585_rr_w0_1 ++ lg00AdvFull_0_2585_rr_w0_2 ++
      lg00AdvFull_0_2585_rr_w0_3 ++ lg00AdvFull_0_2585_rr_w0_4 ++ lg00AdvFull_0_2585_rr_w0_5 ++
      lg00AdvFull_0_2585_rr_w0_6 ++ lg00AdvFull_0_2585_rr_w0_7), (lg00AdvFull_0_2585_rr_w1_0 ++
      lg00AdvFull_0_2585_rr_w1_1 ++ lg00AdvFull_0_2585_rr_w1_2 ++ lg00AdvFull_0_2585_rr_w1_3 ++
      lg00AdvFull_0_2585_rr_w1_4 ++ lg00AdvFull_0_2585_rr_w1_5 ++ lg00AdvFull_0_2585_rr_w1_6 ++
      lg00AdvFull_0_2585_rr_w1_7), (lg00AdvFull_0_2585_rr_w2_0 ++ lg00AdvFull_0_2585_rr_w2_1 ++
      lg00AdvFull_0_2585_rr_w2_2 ++ lg00AdvFull_0_2585_rr_w2_3 ++ lg00AdvFull_0_2585_rr_w2_4 ++
      lg00AdvFull_0_2585_rr_w2_5 ++ lg00AdvFull_0_2585_rr_w2_6 ++ lg00AdvFull_0_2585_rr_w2_7)]

noncomputable def lg00AdvFull_0_2586_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 246, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 246, 32⟩
  target := ⟨[-25, -28], [51, 57], [101, 1], 246, 32⟩
  scale := 136
  outLog := 130
  rounded :=
    [(lg00AdvFull_0_2586_rr_w0_0 ++ lg00AdvFull_0_2586_rr_w0_1 ++ lg00AdvFull_0_2586_rr_w0_2 ++
      lg00AdvFull_0_2586_rr_w0_3 ++ lg00AdvFull_0_2586_rr_w0_4 ++ lg00AdvFull_0_2586_rr_w0_5 ++
      lg00AdvFull_0_2586_rr_w0_6 ++ lg00AdvFull_0_2586_rr_w0_7), (lg00AdvFull_0_2586_rr_w1_0 ++
      lg00AdvFull_0_2586_rr_w1_1 ++ lg00AdvFull_0_2586_rr_w1_2 ++ lg00AdvFull_0_2586_rr_w1_3 ++
      lg00AdvFull_0_2586_rr_w1_4 ++ lg00AdvFull_0_2586_rr_w1_5 ++ lg00AdvFull_0_2586_rr_w1_6 ++
      lg00AdvFull_0_2586_rr_w1_7), (lg00AdvFull_0_2586_rr_w2_0 ++ lg00AdvFull_0_2586_rr_w2_1 ++
      lg00AdvFull_0_2586_rr_w2_2 ++ lg00AdvFull_0_2586_rr_w2_3 ++ lg00AdvFull_0_2586_rr_w2_4 ++
      lg00AdvFull_0_2586_rr_w2_5 ++ lg00AdvFull_0_2586_rr_w2_6 ++ lg00AdvFull_0_2586_rr_w2_7)]

noncomputable def lg00AdvFull_1_23_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [99, 1], 267, 32⟩
  lb := ⟨[-21, -21], [44, 49], [99, 1], 267, 32⟩
  target := ⟨[-33, -37], [69, 79], [99, 1], 267, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_23_0_ir_w0_0 ++ lg00AdvFull_1_23_0_ir_w0_1 ++ lg00AdvFull_1_23_0_ir_w0_2 ++
      lg00AdvFull_1_23_0_ir_w0_3 ++ lg00AdvFull_1_23_0_ir_w0_4 ++ lg00AdvFull_1_23_0_ir_w0_5 ++
      lg00AdvFull_1_23_0_ir_w0_6 ++ lg00AdvFull_1_23_0_ir_w0_7), (lg00AdvFull_1_23_0_ir_w1_0 ++
      lg00AdvFull_1_23_0_ir_w1_1 ++ lg00AdvFull_1_23_0_ir_w1_2 ++ lg00AdvFull_1_23_0_ir_w1_3 ++
      lg00AdvFull_1_23_0_ir_w1_4 ++ lg00AdvFull_1_23_0_ir_w1_5 ++ lg00AdvFull_1_23_0_ir_w1_6 ++
      lg00AdvFull_1_23_0_ir_w1_7), (lg00AdvFull_1_23_0_ir_w2_0 ++ lg00AdvFull_1_23_0_ir_w2_1 ++
      lg00AdvFull_1_23_0_ir_w2_2 ++ lg00AdvFull_1_23_0_ir_w2_3 ++ lg00AdvFull_1_23_0_ir_w2_4 ++
      lg00AdvFull_1_23_0_ir_w2_5 ++ lg00AdvFull_1_23_0_ir_w2_6 ++ lg00AdvFull_1_23_0_ir_w2_7)]

noncomputable def lg00AdvFull_1_23_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [99, 1], 267, 32⟩
  lb := ⟨[-21, -21], [44, 49], [99, 1], 267, 32⟩
  target := ⟨[-33, -37], [68, 79], [99, 1], 267, 32⟩
  scale := 134
  outLog := 132
  rounded :=
    [(lg00AdvFull_1_23_1_ir_w0_0 ++ lg00AdvFull_1_23_1_ir_w0_1 ++ lg00AdvFull_1_23_1_ir_w0_2 ++
      lg00AdvFull_1_23_1_ir_w0_3 ++ lg00AdvFull_1_23_1_ir_w0_4 ++ lg00AdvFull_1_23_1_ir_w0_5 ++
      lg00AdvFull_1_23_1_ir_w0_6 ++ lg00AdvFull_1_23_1_ir_w0_7), (lg00AdvFull_1_23_1_ir_w1_0 ++
      lg00AdvFull_1_23_1_ir_w1_1 ++ lg00AdvFull_1_23_1_ir_w1_2 ++ lg00AdvFull_1_23_1_ir_w1_3 ++
      lg00AdvFull_1_23_1_ir_w1_4 ++ lg00AdvFull_1_23_1_ir_w1_5 ++ lg00AdvFull_1_23_1_ir_w1_6 ++
      lg00AdvFull_1_23_1_ir_w1_7), (lg00AdvFull_1_23_1_ir_w2_0 ++ lg00AdvFull_1_23_1_ir_w2_1 ++
      lg00AdvFull_1_23_1_ir_w2_2 ++ lg00AdvFull_1_23_1_ir_w2_3 ++ lg00AdvFull_1_23_1_ir_w2_4 ++
      lg00AdvFull_1_23_1_ir_w2_5 ++ lg00AdvFull_1_23_1_ir_w2_6 ++ lg00AdvFull_1_23_1_ir_w2_7)]


end KAM.LG00Cert
