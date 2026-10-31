/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Format
public import KAM.LG00Cert.Data.Leaves
public import KAM.LG00Cert.Data.B1

/-!
# LG00 advice records and books, part 2 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

noncomputable def lg00BookFull_1 : AdviceBook := [
  ([0, 7159], .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_7159_ri lg00AdvZero), ([0, 7160],
    .packed 128 lg00AdvZero lg00AdvZero lg00AdvFull_0_7160_ri lg00AdvZero), ([0, 7161], .packed 128
    lg00AdvFull_0_7161_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7229], .packed 128
    lg00AdvFull_0_7229_rr lg00AdvZero lg00AdvZero lg00AdvZero), ([0, 7230], .packed 128 lg00AdvZero
    lg00AdvZero lg00AdvFull_0_7230_ri lg00AdvZero), ([0, 7231], .packed 128 lg00AdvZero lg00AdvZero
    lg00AdvFull_0_7231_ri lg00AdvZero), ([0, 7232], .packed 128 lg00AdvFull_0_7232_rr lg00AdvZero
    lg00AdvZero lg00AdvZero), ([0, 7233], .packed 128 lg00AdvFull_0_7233_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 7235], .packed 128 lg00AdvFull_0_7235_rr lg00AdvZero lg00AdvZero
    lg00AdvZero), ([0, 7236], .packed 128 lg00AdvFull_0_7236_rr lg00AdvZero lg00AdvZero
    lg00AdvZero)]

noncomputable def lg00AdvLow_3_0_0_0_0_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 271, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 271, 32⟩
  target := ⟨[-15, -17], [31, 35], [101, 1], 271, 32⟩
  scale := 204
  outLog := 198
  rounded :=
    [(lg00AdvLow_3_0_0_0_0_rr_w0_0 ++ lg00AdvLow_3_0_0_0_0_rr_w0_1 ++ lg00AdvLow_3_0_0_0_0_rr_w0_2
      ++ lg00AdvLow_3_0_0_0_0_rr_w0_3 ++ lg00AdvLow_3_0_0_0_0_rr_w0_4 ++
      lg00AdvLow_3_0_0_0_0_rr_w0_5 ++ lg00AdvLow_3_0_0_0_0_rr_w0_6 ++
      lg00AdvLow_3_0_0_0_0_rr_w0_7), (lg00AdvLow_3_0_0_0_0_rr_w1_0 ++ lg00AdvLow_3_0_0_0_0_rr_w1_1
      ++ lg00AdvLow_3_0_0_0_0_rr_w1_2 ++ lg00AdvLow_3_0_0_0_0_rr_w1_3 ++
      lg00AdvLow_3_0_0_0_0_rr_w1_4 ++ lg00AdvLow_3_0_0_0_0_rr_w1_5 ++ lg00AdvLow_3_0_0_0_0_rr_w1_6
      ++ lg00AdvLow_3_0_0_0_0_rr_w1_7), (lg00AdvLow_3_0_0_0_0_rr_w2_0 ++
      lg00AdvLow_3_0_0_0_0_rr_w2_1 ++ lg00AdvLow_3_0_0_0_0_rr_w2_2 ++ lg00AdvLow_3_0_0_0_0_rr_w2_3
      ++ lg00AdvLow_3_0_0_0_0_rr_w2_4 ++ lg00AdvLow_3_0_0_0_0_rr_w2_5 ++
      lg00AdvLow_3_0_0_0_0_rr_w2_6 ++ lg00AdvLow_3_0_0_0_0_rr_w2_7)]

noncomputable def lg00AdvLow_3_0_0_0_1_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 263, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 263, 32⟩
  target := ⟨[-17, -22], [35, 45], [101, 1], 263, 32⟩
  scale := 203
  outLog := 198
  rounded :=
    [(lg00AdvLow_3_0_0_0_1_rr_w0_0 ++ lg00AdvLow_3_0_0_0_1_rr_w0_1 ++ lg00AdvLow_3_0_0_0_1_rr_w0_2
      ++ lg00AdvLow_3_0_0_0_1_rr_w0_3 ++ lg00AdvLow_3_0_0_0_1_rr_w0_4 ++
      lg00AdvLow_3_0_0_0_1_rr_w0_5 ++ lg00AdvLow_3_0_0_0_1_rr_w0_6 ++
      lg00AdvLow_3_0_0_0_1_rr_w0_7), (lg00AdvLow_3_0_0_0_1_rr_w1_0 ++ lg00AdvLow_3_0_0_0_1_rr_w1_1
      ++ lg00AdvLow_3_0_0_0_1_rr_w1_2 ++ lg00AdvLow_3_0_0_0_1_rr_w1_3 ++
      lg00AdvLow_3_0_0_0_1_rr_w1_4 ++ lg00AdvLow_3_0_0_0_1_rr_w1_5 ++ lg00AdvLow_3_0_0_0_1_rr_w1_6
      ++ lg00AdvLow_3_0_0_0_1_rr_w1_7), (lg00AdvLow_3_0_0_0_1_rr_w2_0 ++
      lg00AdvLow_3_0_0_0_1_rr_w2_1 ++ lg00AdvLow_3_0_0_0_1_rr_w2_2 ++ lg00AdvLow_3_0_0_0_1_rr_w2_3
      ++ lg00AdvLow_3_0_0_0_1_rr_w2_4 ++ lg00AdvLow_3_0_0_0_1_rr_w2_5 ++
      lg00AdvLow_3_0_0_0_1_rr_w2_6 ++ lg00AdvLow_3_0_0_0_1_rr_w2_7)]

noncomputable def lg00AdvLow_3_0_0_0_2_ii : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  target := ⟨[-16, -17], [33, 35], [101, 1], 260, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_3_0_0_0_2_ii_w0_0 ++ lg00AdvLow_3_0_0_0_2_ii_w0_1 ++ lg00AdvLow_3_0_0_0_2_ii_w0_2
      ++ lg00AdvLow_3_0_0_0_2_ii_w0_3 ++ lg00AdvLow_3_0_0_0_2_ii_w0_4 ++
      lg00AdvLow_3_0_0_0_2_ii_w0_5 ++ lg00AdvLow_3_0_0_0_2_ii_w0_6 ++
      lg00AdvLow_3_0_0_0_2_ii_w0_7), (lg00AdvLow_3_0_0_0_2_ii_w1_0 ++ lg00AdvLow_3_0_0_0_2_ii_w1_1
      ++ lg00AdvLow_3_0_0_0_2_ii_w1_2 ++ lg00AdvLow_3_0_0_0_2_ii_w1_3 ++
      lg00AdvLow_3_0_0_0_2_ii_w1_4 ++ lg00AdvLow_3_0_0_0_2_ii_w1_5 ++ lg00AdvLow_3_0_0_0_2_ii_w1_6
      ++ lg00AdvLow_3_0_0_0_2_ii_w1_7), (lg00AdvLow_3_0_0_0_2_ii_w2_0 ++
      lg00AdvLow_3_0_0_0_2_ii_w2_1 ++ lg00AdvLow_3_0_0_0_2_ii_w2_2 ++ lg00AdvLow_3_0_0_0_2_ii_w2_3
      ++ lg00AdvLow_3_0_0_0_2_ii_w2_4 ++ lg00AdvLow_3_0_0_0_2_ii_w2_5 ++
      lg00AdvLow_3_0_0_0_2_ii_w2_6 ++ lg00AdvLow_3_0_0_0_2_ii_w2_7)]

noncomputable def lg00AdvLow_3_0_0_0_3_ii : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  target := ⟨[-16, -19], [33, 39], [101, 1], 260, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_3_0_0_0_3_ii_w0_0 ++ lg00AdvLow_3_0_0_0_3_ii_w0_1 ++ lg00AdvLow_3_0_0_0_3_ii_w0_2
      ++ lg00AdvLow_3_0_0_0_3_ii_w0_3 ++ lg00AdvLow_3_0_0_0_3_ii_w0_4 ++
      lg00AdvLow_3_0_0_0_3_ii_w0_5 ++ lg00AdvLow_3_0_0_0_3_ii_w0_6 ++
      lg00AdvLow_3_0_0_0_3_ii_w0_7), (lg00AdvLow_3_0_0_0_3_ii_w1_0 ++ lg00AdvLow_3_0_0_0_3_ii_w1_1
      ++ lg00AdvLow_3_0_0_0_3_ii_w1_2 ++ lg00AdvLow_3_0_0_0_3_ii_w1_3 ++
      lg00AdvLow_3_0_0_0_3_ii_w1_4 ++ lg00AdvLow_3_0_0_0_3_ii_w1_5 ++ lg00AdvLow_3_0_0_0_3_ii_w1_6
      ++ lg00AdvLow_3_0_0_0_3_ii_w1_7), (lg00AdvLow_3_0_0_0_3_ii_w2_0 ++
      lg00AdvLow_3_0_0_0_3_ii_w2_1 ++ lg00AdvLow_3_0_0_0_3_ii_w2_2 ++ lg00AdvLow_3_0_0_0_3_ii_w2_3
      ++ lg00AdvLow_3_0_0_0_3_ii_w2_4 ++ lg00AdvLow_3_0_0_0_3_ii_w2_5 ++
      lg00AdvLow_3_0_0_0_3_ii_w2_6 ++ lg00AdvLow_3_0_0_0_3_ii_w2_7)]

noncomputable def lg00AdvLow_3_0_0_1_0_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 264, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 264, 32⟩
  target := ⟨[-15, -18], [31, 37], [101, 1], 264, 32⟩
  scale := 204
  outLog := 196
  rounded :=
    [(lg00AdvLow_3_0_0_1_0_rr_w0_0 ++ lg00AdvLow_3_0_0_1_0_rr_w0_1 ++ lg00AdvLow_3_0_0_1_0_rr_w0_2
      ++ lg00AdvLow_3_0_0_1_0_rr_w0_3 ++ lg00AdvLow_3_0_0_1_0_rr_w0_4 ++
      lg00AdvLow_3_0_0_1_0_rr_w0_5 ++ lg00AdvLow_3_0_0_1_0_rr_w0_6 ++
      lg00AdvLow_3_0_0_1_0_rr_w0_7), (lg00AdvLow_3_0_0_1_0_rr_w1_0 ++ lg00AdvLow_3_0_0_1_0_rr_w1_1
      ++ lg00AdvLow_3_0_0_1_0_rr_w1_2 ++ lg00AdvLow_3_0_0_1_0_rr_w1_3 ++
      lg00AdvLow_3_0_0_1_0_rr_w1_4 ++ lg00AdvLow_3_0_0_1_0_rr_w1_5 ++ lg00AdvLow_3_0_0_1_0_rr_w1_6
      ++ lg00AdvLow_3_0_0_1_0_rr_w1_7), (lg00AdvLow_3_0_0_1_0_rr_w2_0 ++
      lg00AdvLow_3_0_0_1_0_rr_w2_1 ++ lg00AdvLow_3_0_0_1_0_rr_w2_2 ++ lg00AdvLow_3_0_0_1_0_rr_w2_3
      ++ lg00AdvLow_3_0_0_1_0_rr_w2_4 ++ lg00AdvLow_3_0_0_1_0_rr_w2_5 ++
      lg00AdvLow_3_0_0_1_0_rr_w2_6 ++ lg00AdvLow_3_0_0_1_0_rr_w2_7)]

noncomputable def lg00AdvLow_3_0_0_1_1_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 267, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 267, 32⟩
  target := ⟨[-18, -22], [37, 45], [101, 1], 267, 32⟩
  scale := 203
  outLog := 198
  rounded :=
    [(lg00AdvLow_3_0_0_1_1_rr_w0_0 ++ lg00AdvLow_3_0_0_1_1_rr_w0_1 ++ lg00AdvLow_3_0_0_1_1_rr_w0_2
      ++ lg00AdvLow_3_0_0_1_1_rr_w0_3 ++ lg00AdvLow_3_0_0_1_1_rr_w0_4 ++
      lg00AdvLow_3_0_0_1_1_rr_w0_5 ++ lg00AdvLow_3_0_0_1_1_rr_w0_6 ++
      lg00AdvLow_3_0_0_1_1_rr_w0_7), (lg00AdvLow_3_0_0_1_1_rr_w1_0 ++ lg00AdvLow_3_0_0_1_1_rr_w1_1
      ++ lg00AdvLow_3_0_0_1_1_rr_w1_2 ++ lg00AdvLow_3_0_0_1_1_rr_w1_3 ++
      lg00AdvLow_3_0_0_1_1_rr_w1_4 ++ lg00AdvLow_3_0_0_1_1_rr_w1_5 ++ lg00AdvLow_3_0_0_1_1_rr_w1_6
      ++ lg00AdvLow_3_0_0_1_1_rr_w1_7), (lg00AdvLow_3_0_0_1_1_rr_w2_0 ++
      lg00AdvLow_3_0_0_1_1_rr_w2_1 ++ lg00AdvLow_3_0_0_1_1_rr_w2_2 ++ lg00AdvLow_3_0_0_1_1_rr_w2_3
      ++ lg00AdvLow_3_0_0_1_1_rr_w2_4 ++ lg00AdvLow_3_0_0_1_1_rr_w2_5 ++
      lg00AdvLow_3_0_0_1_1_rr_w2_6 ++ lg00AdvLow_3_0_0_1_1_rr_w2_7)]

noncomputable def lg00AdvLow_3_0_0_1_2_ii : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  target := ⟨[-16, -17], [33, 35], [101, 1], 260, 32⟩
  scale := 204
  outLog := 198
  rounded :=
    [(lg00AdvLow_3_0_0_1_2_ii_w0_0 ++ lg00AdvLow_3_0_0_1_2_ii_w0_1 ++ lg00AdvLow_3_0_0_1_2_ii_w0_2
      ++ lg00AdvLow_3_0_0_1_2_ii_w0_3 ++ lg00AdvLow_3_0_0_1_2_ii_w0_4 ++
      lg00AdvLow_3_0_0_1_2_ii_w0_5 ++ lg00AdvLow_3_0_0_1_2_ii_w0_6 ++
      lg00AdvLow_3_0_0_1_2_ii_w0_7), (lg00AdvLow_3_0_0_1_2_ii_w1_0 ++ lg00AdvLow_3_0_0_1_2_ii_w1_1
      ++ lg00AdvLow_3_0_0_1_2_ii_w1_2 ++ lg00AdvLow_3_0_0_1_2_ii_w1_3 ++
      lg00AdvLow_3_0_0_1_2_ii_w1_4 ++ lg00AdvLow_3_0_0_1_2_ii_w1_5 ++ lg00AdvLow_3_0_0_1_2_ii_w1_6
      ++ lg00AdvLow_3_0_0_1_2_ii_w1_7), (lg00AdvLow_3_0_0_1_2_ii_w2_0 ++
      lg00AdvLow_3_0_0_1_2_ii_w2_1 ++ lg00AdvLow_3_0_0_1_2_ii_w2_2 ++ lg00AdvLow_3_0_0_1_2_ii_w2_3
      ++ lg00AdvLow_3_0_0_1_2_ii_w2_4 ++ lg00AdvLow_3_0_0_1_2_ii_w2_5 ++
      lg00AdvLow_3_0_0_1_2_ii_w2_6 ++ lg00AdvLow_3_0_0_1_2_ii_w2_7)]

noncomputable def lg00AdvLow_3_0_0_1_3_ii : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  target := ⟨[-16, -20], [33, 41], [101, 1], 260, 32⟩
  scale := 204
  outLog := 196
  rounded :=
    [(lg00AdvLow_3_0_0_1_3_ii_w0_0 ++ lg00AdvLow_3_0_0_1_3_ii_w0_1 ++ lg00AdvLow_3_0_0_1_3_ii_w0_2
      ++ lg00AdvLow_3_0_0_1_3_ii_w0_3 ++ lg00AdvLow_3_0_0_1_3_ii_w0_4 ++
      lg00AdvLow_3_0_0_1_3_ii_w0_5 ++ lg00AdvLow_3_0_0_1_3_ii_w0_6 ++
      lg00AdvLow_3_0_0_1_3_ii_w0_7), (lg00AdvLow_3_0_0_1_3_ii_w1_0 ++ lg00AdvLow_3_0_0_1_3_ii_w1_1
      ++ lg00AdvLow_3_0_0_1_3_ii_w1_2 ++ lg00AdvLow_3_0_0_1_3_ii_w1_3 ++
      lg00AdvLow_3_0_0_1_3_ii_w1_4 ++ lg00AdvLow_3_0_0_1_3_ii_w1_5 ++ lg00AdvLow_3_0_0_1_3_ii_w1_6
      ++ lg00AdvLow_3_0_0_1_3_ii_w1_7), (lg00AdvLow_3_0_0_1_3_ii_w2_0 ++
      lg00AdvLow_3_0_0_1_3_ii_w2_1 ++ lg00AdvLow_3_0_0_1_3_ii_w2_2 ++ lg00AdvLow_3_0_0_1_3_ii_w2_3
      ++ lg00AdvLow_3_0_0_1_3_ii_w2_4 ++ lg00AdvLow_3_0_0_1_3_ii_w2_5 ++
      lg00AdvLow_3_0_0_1_3_ii_w2_6 ++ lg00AdvLow_3_0_0_1_3_ii_w2_7)]

noncomputable def lg00AdvLow_3_0_1_1_0_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 257, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 257, 32⟩
  target := ⟨[-15, -18], [31, 37], [101, 1], 257, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_3_0_1_1_0_rr_w0_0 ++ lg00AdvLow_3_0_1_1_0_rr_w0_1 ++ lg00AdvLow_3_0_1_1_0_rr_w0_2
      ++ lg00AdvLow_3_0_1_1_0_rr_w0_3 ++ lg00AdvLow_3_0_1_1_0_rr_w0_4 ++
      lg00AdvLow_3_0_1_1_0_rr_w0_5 ++ lg00AdvLow_3_0_1_1_0_rr_w0_6 ++
      lg00AdvLow_3_0_1_1_0_rr_w0_7), (lg00AdvLow_3_0_1_1_0_rr_w1_0 ++ lg00AdvLow_3_0_1_1_0_rr_w1_1
      ++ lg00AdvLow_3_0_1_1_0_rr_w1_2 ++ lg00AdvLow_3_0_1_1_0_rr_w1_3 ++
      lg00AdvLow_3_0_1_1_0_rr_w1_4 ++ lg00AdvLow_3_0_1_1_0_rr_w1_5 ++ lg00AdvLow_3_0_1_1_0_rr_w1_6
      ++ lg00AdvLow_3_0_1_1_0_rr_w1_7), (lg00AdvLow_3_0_1_1_0_rr_w2_0 ++
      lg00AdvLow_3_0_1_1_0_rr_w2_1 ++ lg00AdvLow_3_0_1_1_0_rr_w2_2 ++ lg00AdvLow_3_0_1_1_0_rr_w2_3
      ++ lg00AdvLow_3_0_1_1_0_rr_w2_4 ++ lg00AdvLow_3_0_1_1_0_rr_w2_5 ++
      lg00AdvLow_3_0_1_1_0_rr_w2_6 ++ lg00AdvLow_3_0_1_1_0_rr_w2_7)]

noncomputable def lg00AdvLow_3_0_1_1_1_rr : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 271, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 271, 32⟩
  target := ⟨[-18, -23], [36, 47], [101, 1], 271, 32⟩
  scale := 203
  outLog := 198
  rounded :=
    [(lg00AdvLow_3_0_1_1_1_rr_w0_0 ++ lg00AdvLow_3_0_1_1_1_rr_w0_1 ++ lg00AdvLow_3_0_1_1_1_rr_w0_2
      ++ lg00AdvLow_3_0_1_1_1_rr_w0_3 ++ lg00AdvLow_3_0_1_1_1_rr_w0_4 ++
      lg00AdvLow_3_0_1_1_1_rr_w0_5 ++ lg00AdvLow_3_0_1_1_1_rr_w0_6 ++
      lg00AdvLow_3_0_1_1_1_rr_w0_7), (lg00AdvLow_3_0_1_1_1_rr_w1_0 ++ lg00AdvLow_3_0_1_1_1_rr_w1_1
      ++ lg00AdvLow_3_0_1_1_1_rr_w1_2 ++ lg00AdvLow_3_0_1_1_1_rr_w1_3 ++
      lg00AdvLow_3_0_1_1_1_rr_w1_4 ++ lg00AdvLow_3_0_1_1_1_rr_w1_5 ++ lg00AdvLow_3_0_1_1_1_rr_w1_6
      ++ lg00AdvLow_3_0_1_1_1_rr_w1_7), (lg00AdvLow_3_0_1_1_1_rr_w2_0 ++
      lg00AdvLow_3_0_1_1_1_rr_w2_1 ++ lg00AdvLow_3_0_1_1_1_rr_w2_2 ++ lg00AdvLow_3_0_1_1_1_rr_w2_3
      ++ lg00AdvLow_3_0_1_1_1_rr_w2_4 ++ lg00AdvLow_3_0_1_1_1_rr_w2_5 ++
      lg00AdvLow_3_0_1_1_1_rr_w2_6 ++ lg00AdvLow_3_0_1_1_1_rr_w2_7)]

noncomputable def lg00AdvLow_3_0_1_1_2_ii : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  target := ⟨[-16, -17], [33, 35], [101, 1], 260, 32⟩
  scale := 204
  outLog := 198
  rounded :=
    [(lg00AdvLow_3_0_1_1_2_ii_w0_0 ++ lg00AdvLow_3_0_1_1_2_ii_w0_1 ++ lg00AdvLow_3_0_1_1_2_ii_w0_2
      ++ lg00AdvLow_3_0_1_1_2_ii_w0_3 ++ lg00AdvLow_3_0_1_1_2_ii_w0_4 ++
      lg00AdvLow_3_0_1_1_2_ii_w0_5 ++ lg00AdvLow_3_0_1_1_2_ii_w0_6 ++
      lg00AdvLow_3_0_1_1_2_ii_w0_7), (lg00AdvLow_3_0_1_1_2_ii_w1_0 ++ lg00AdvLow_3_0_1_1_2_ii_w1_1
      ++ lg00AdvLow_3_0_1_1_2_ii_w1_2 ++ lg00AdvLow_3_0_1_1_2_ii_w1_3 ++
      lg00AdvLow_3_0_1_1_2_ii_w1_4 ++ lg00AdvLow_3_0_1_1_2_ii_w1_5 ++ lg00AdvLow_3_0_1_1_2_ii_w1_6
      ++ lg00AdvLow_3_0_1_1_2_ii_w1_7), (lg00AdvLow_3_0_1_1_2_ii_w2_0 ++
      lg00AdvLow_3_0_1_1_2_ii_w2_1 ++ lg00AdvLow_3_0_1_1_2_ii_w2_2 ++ lg00AdvLow_3_0_1_1_2_ii_w2_3
      ++ lg00AdvLow_3_0_1_1_2_ii_w2_4 ++ lg00AdvLow_3_0_1_1_2_ii_w2_5 ++
      lg00AdvLow_3_0_1_1_2_ii_w2_6 ++ lg00AdvLow_3_0_1_1_2_ii_w2_7)]

noncomputable def lg00AdvLow_3_0_1_1_3_ii : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  lb := ⟨[-20, -25], [41, 51], [101, 1], 260, 32⟩
  target := ⟨[-16, -20], [33, 41], [101, 1], 260, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_3_0_1_1_3_ii_w0_0 ++ lg00AdvLow_3_0_1_1_3_ii_w0_1 ++ lg00AdvLow_3_0_1_1_3_ii_w0_2
      ++ lg00AdvLow_3_0_1_1_3_ii_w0_3 ++ lg00AdvLow_3_0_1_1_3_ii_w0_4 ++
      lg00AdvLow_3_0_1_1_3_ii_w0_5 ++ lg00AdvLow_3_0_1_1_3_ii_w0_6 ++
      lg00AdvLow_3_0_1_1_3_ii_w0_7), (lg00AdvLow_3_0_1_1_3_ii_w1_0 ++ lg00AdvLow_3_0_1_1_3_ii_w1_1
      ++ lg00AdvLow_3_0_1_1_3_ii_w1_2 ++ lg00AdvLow_3_0_1_1_3_ii_w1_3 ++
      lg00AdvLow_3_0_1_1_3_ii_w1_4 ++ lg00AdvLow_3_0_1_1_3_ii_w1_5 ++ lg00AdvLow_3_0_1_1_3_ii_w1_6
      ++ lg00AdvLow_3_0_1_1_3_ii_w1_7), (lg00AdvLow_3_0_1_1_3_ii_w2_0 ++
      lg00AdvLow_3_0_1_1_3_ii_w2_1 ++ lg00AdvLow_3_0_1_1_3_ii_w2_2 ++ lg00AdvLow_3_0_1_1_3_ii_w2_3
      ++ lg00AdvLow_3_0_1_1_3_ii_w2_4 ++ lg00AdvLow_3_0_1_1_3_ii_w2_5 ++
      lg00AdvLow_3_0_1_1_3_ii_w2_6 ++ lg00AdvLow_3_0_1_1_3_ii_w2_7)]

noncomputable def lg00AdvLow_3_1_0_0_0_rr : PackedAdvice where
  la := ⟨[-16, -17], [33, 35], [73, 1], 271, 32⟩
  lb := ⟨[-15, -19], [31, 39], [73, 1], 271, 32⟩
  target := ⟨[-18, -20], [37, 41], [73, 1], 271, 32⟩
  scale := 204
  outLog := 199
  rounded :=
    [(lg00AdvLow_3_1_0_0_0_rr_w0_0 ++ lg00AdvLow_3_1_0_0_0_rr_w0_1 ++ lg00AdvLow_3_1_0_0_0_rr_w0_2
      ++ lg00AdvLow_3_1_0_0_0_rr_w0_3 ++ lg00AdvLow_3_1_0_0_0_rr_w0_4 ++
      lg00AdvLow_3_1_0_0_0_rr_w0_5), (lg00AdvLow_3_1_0_0_0_rr_w1_0 ++ lg00AdvLow_3_1_0_0_0_rr_w1_1
      ++ lg00AdvLow_3_1_0_0_0_rr_w1_2 ++ lg00AdvLow_3_1_0_0_0_rr_w1_3 ++
      lg00AdvLow_3_1_0_0_0_rr_w1_4 ++ lg00AdvLow_3_1_0_0_0_rr_w1_5)]

noncomputable def lg00AdvLow_3_1_0_0_1_rr : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [73, 1], 261, 32⟩
  lb := ⟨[-14, -19], [29, 39], [73, 1], 261, 32⟩
  target := ⟨[-18, -21], [37, 43], [73, 1], 261, 32⟩
  scale := 204
  outLog := 198
  rounded :=
    [(lg00AdvLow_3_1_0_0_1_rr_w0_0 ++ lg00AdvLow_3_1_0_0_1_rr_w0_1 ++ lg00AdvLow_3_1_0_0_1_rr_w0_2
      ++ lg00AdvLow_3_1_0_0_1_rr_w0_3 ++ lg00AdvLow_3_1_0_0_1_rr_w0_4 ++
      lg00AdvLow_3_1_0_0_1_rr_w0_5)]

noncomputable def lg00AdvLow_3_1_0_1_0_rr : PackedAdvice where
  la := ⟨[-16, -17], [33, 35], [73, 1], 266, 32⟩
  lb := ⟨[-14, -19], [29, 39], [73, 1], 266, 32⟩
  target := ⟨[-19, -21], [38, 43], [73, 1], 266, 32⟩
  scale := 203
  outLog := 200
  rounded :=
    [(lg00AdvLow_3_1_0_1_0_rr_w0_0 ++ lg00AdvLow_3_1_0_1_0_rr_w0_1 ++ lg00AdvLow_3_1_0_1_0_rr_w0_2
      ++ lg00AdvLow_3_1_0_1_0_rr_w0_3 ++ lg00AdvLow_3_1_0_1_0_rr_w0_4 ++
      lg00AdvLow_3_1_0_1_0_rr_w0_5), (lg00AdvLow_3_1_0_1_0_rr_w1_0 ++ lg00AdvLow_3_1_0_1_0_rr_w1_1
      ++ lg00AdvLow_3_1_0_1_0_rr_w1_2 ++ lg00AdvLow_3_1_0_1_0_rr_w1_3 ++
      lg00AdvLow_3_1_0_1_0_rr_w1_4 ++ lg00AdvLow_3_1_0_1_0_rr_w1_5)]

noncomputable def lg00AdvLow_3_1_0_1_1_rr : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [75, 1], 265, 32⟩
  lb := ⟨[-14, -20], [29, 41], [75, 1], 265, 32⟩
  target := ⟨[-18, -21], [37, 43], [75, 1], 265, 32⟩
  scale := 204
  outLog := 199
  rounded :=
    [(lg00AdvLow_3_1_0_1_1_rr_w0_0 ++ lg00AdvLow_3_1_0_1_1_rr_w0_1 ++ lg00AdvLow_3_1_0_1_1_rr_w0_2
      ++ lg00AdvLow_3_1_0_1_1_rr_w0_3 ++ lg00AdvLow_3_1_0_1_1_rr_w0_4 ++
      lg00AdvLow_3_1_0_1_1_rr_w0_5)]

noncomputable def lg00AdvLow_3_1_1_0_0_rr : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [73, 1], 265, 32⟩
  lb := ⟨[-15, -19], [31, 39], [73, 1], 265, 32⟩
  target := ⟨[-18, -20], [37, 41], [73, 1], 265, 32⟩
  scale := 204
  outLog := 199
  rounded :=
    [(lg00AdvLow_3_1_1_0_0_rr_w0_0 ++ lg00AdvLow_3_1_1_0_0_rr_w0_1 ++ lg00AdvLow_3_1_1_0_0_rr_w0_2
      ++ lg00AdvLow_3_1_1_0_0_rr_w0_3 ++ lg00AdvLow_3_1_1_0_0_rr_w0_4 ++
      lg00AdvLow_3_1_1_0_0_rr_w0_5)]

noncomputable def lg00AdvLow_3_1_1_0_1_rr : PackedAdvice where
  la := ⟨[-15, -16], [31, 33], [71, 1], 265, 32⟩
  lb := ⟨[-14, -19], [29, 39], [71, 1], 265, 32⟩
  target := ⟨[-17, -21], [35, 43], [71, 1], 265, 32⟩
  scale := 203
  outLog := 200
  rounded :=
    [(lg00AdvLow_3_1_1_0_1_rr_w0_0 ++ lg00AdvLow_3_1_1_0_1_rr_w0_1 ++ lg00AdvLow_3_1_1_0_1_rr_w0_2
      ++ lg00AdvLow_3_1_1_0_1_rr_w0_3 ++ lg00AdvLow_3_1_1_0_1_rr_w0_4 ++
      lg00AdvLow_3_1_1_0_1_rr_w0_5)]

noncomputable def lg00AdvLow_3_1_1_1_0_rr : PackedAdvice where
  la := ⟨[-15, -17], [31, 35], [73, 1], 261, 32⟩
  lb := ⟨[-14, -19], [29, 39], [73, 1], 261, 32⟩
  target := ⟨[-18, -21], [37, 43], [73, 1], 261, 32⟩
  scale := 204
  outLog := 198
  rounded :=
    [(lg00AdvLow_3_1_1_1_0_rr_w0_0 ++ lg00AdvLow_3_1_1_1_0_rr_w0_1 ++ lg00AdvLow_3_1_1_1_0_rr_w0_2
      ++ lg00AdvLow_3_1_1_1_0_rr_w0_3 ++ lg00AdvLow_3_1_1_1_0_rr_w0_4 ++
      lg00AdvLow_3_1_1_1_0_rr_w0_5)]

noncomputable def lg00AdvLow_3_1_1_1_1_rr : PackedAdvice where
  la := ⟨[-15, -16], [31, 33], [73, 1], 270, 32⟩
  lb := ⟨[-14, -20], [29, 41], [73, 1], 270, 32⟩
  target := ⟨[-18, -21], [37, 43], [73, 1], 270, 32⟩
  scale := 203
  outLog := 200
  rounded :=
    [(lg00AdvLow_3_1_1_1_1_rr_w0_0 ++ lg00AdvLow_3_1_1_1_1_rr_w0_1 ++ lg00AdvLow_3_1_1_1_1_rr_w0_2
      ++ lg00AdvLow_3_1_1_1_1_rr_w0_3 ++ lg00AdvLow_3_1_1_1_1_rr_w0_4 ++
      lg00AdvLow_3_1_1_1_1_rr_w0_5)]

noncomputable def lg00AdvLow_1_0_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-24, -28], [47, 60], [110, 1], 268, 32⟩
  target := ⟨[-18, -20], [35, 44], [110, 1], 268, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_0_0_ir_w0_0 ++ lg00AdvLow_1_0_0_ir_w0_1 ++ lg00AdvLow_1_0_0_ir_w0_2 ++
      lg00AdvLow_1_0_0_ir_w0_3 ++ lg00AdvLow_1_0_0_ir_w0_4 ++ lg00AdvLow_1_0_0_ir_w0_5 ++
      lg00AdvLow_1_0_0_ir_w0_6 ++ lg00AdvLow_1_0_0_ir_w0_7), (lg00AdvLow_1_0_0_ir_w1_0 ++
      lg00AdvLow_1_0_0_ir_w1_1 ++ lg00AdvLow_1_0_0_ir_w1_2 ++ lg00AdvLow_1_0_0_ir_w1_3 ++
      lg00AdvLow_1_0_0_ir_w1_4 ++ lg00AdvLow_1_0_0_ir_w1_5 ++ lg00AdvLow_1_0_0_ir_w1_6 ++
      lg00AdvLow_1_0_0_ir_w1_7), (lg00AdvLow_1_0_0_ir_w2_0 ++ lg00AdvLow_1_0_0_ir_w2_1 ++
      lg00AdvLow_1_0_0_ir_w2_2 ++ lg00AdvLow_1_0_0_ir_w2_3 ++ lg00AdvLow_1_0_0_ir_w2_4 ++
      lg00AdvLow_1_0_0_ir_w2_5 ++ lg00AdvLow_1_0_0_ir_w2_6 ++ lg00AdvLow_1_0_0_ir_w2_7)]

noncomputable def lg00AdvLow_1_0_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-24, -28], [47, 60], [110, 1], 268, 32⟩
  target := ⟨[-18, -20], [35, 45], [110, 1], 268, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_0_1_ir_w0_0 ++ lg00AdvLow_1_0_1_ir_w0_1 ++ lg00AdvLow_1_0_1_ir_w0_2 ++
      lg00AdvLow_1_0_1_ir_w0_3 ++ lg00AdvLow_1_0_1_ir_w0_4 ++ lg00AdvLow_1_0_1_ir_w0_5 ++
      lg00AdvLow_1_0_1_ir_w0_6 ++ lg00AdvLow_1_0_1_ir_w0_7), (lg00AdvLow_1_0_1_ir_w1_0 ++
      lg00AdvLow_1_0_1_ir_w1_1 ++ lg00AdvLow_1_0_1_ir_w1_2 ++ lg00AdvLow_1_0_1_ir_w1_3 ++
      lg00AdvLow_1_0_1_ir_w1_4 ++ lg00AdvLow_1_0_1_ir_w1_5 ++ lg00AdvLow_1_0_1_ir_w1_6 ++
      lg00AdvLow_1_0_1_ir_w1_7), (lg00AdvLow_1_0_1_ir_w2_0 ++ lg00AdvLow_1_0_1_ir_w2_1 ++
      lg00AdvLow_1_0_1_ir_w2_2 ++ lg00AdvLow_1_0_1_ir_w2_3 ++ lg00AdvLow_1_0_1_ir_w2_4 ++
      lg00AdvLow_1_0_1_ir_w2_5 ++ lg00AdvLow_1_0_1_ir_w2_6 ++ lg00AdvLow_1_0_1_ir_w2_7)]

noncomputable def lg00AdvLow_0_46_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [91, 1], 214, 32⟩
  lb := ⟨[-19, -24], [39, 47], [91, 1], 214, 32⟩
  target := ⟨[0, -2], [1, 5], [91, 1], 214, 32⟩
  scale := 213
  outLog := 175
  rounded :=
    [(lg00AdvLow_0_46_ri_w0_0 ++ lg00AdvLow_0_46_ri_w0_1 ++ lg00AdvLow_0_46_ri_w0_2 ++
      lg00AdvLow_0_46_ri_w0_3 ++ lg00AdvLow_0_46_ri_w0_4 ++ lg00AdvLow_0_46_ri_w0_5 ++
      lg00AdvLow_0_46_ri_w0_6), (lg00AdvLow_0_46_ri_w1_0 ++ lg00AdvLow_0_46_ri_w1_1 ++
      lg00AdvLow_0_46_ri_w1_2 ++ lg00AdvLow_0_46_ri_w1_3 ++ lg00AdvLow_0_46_ri_w1_4 ++
      lg00AdvLow_0_46_ri_w1_5 ++ lg00AdvLow_0_46_ri_w1_6), (lg00AdvLow_0_46_ri_w2_0 ++
      lg00AdvLow_0_46_ri_w2_1 ++ lg00AdvLow_0_46_ri_w2_2 ++ lg00AdvLow_0_46_ri_w2_3 ++
      lg00AdvLow_0_46_ri_w2_4 ++ lg00AdvLow_0_46_ri_w2_5 ++ lg00AdvLow_0_46_ri_w2_6)]

noncomputable def lg00AdvLow_0_48_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 214, 32⟩
  lb := ⟨[-19, -24], [39, 49], [93, 1], 214, 32⟩
  target := ⟨[0, -2], [1, 5], [93, 1], 214, 32⟩
  scale := 213
  outLog := 176
  rounded :=
    [(lg00AdvLow_0_48_rr_w0_0 ++ lg00AdvLow_0_48_rr_w0_1 ++ lg00AdvLow_0_48_rr_w0_2 ++
      lg00AdvLow_0_48_rr_w0_3 ++ lg00AdvLow_0_48_rr_w0_4 ++ lg00AdvLow_0_48_rr_w0_5 ++
      lg00AdvLow_0_48_rr_w0_6), (lg00AdvLow_0_48_rr_w1_0 ++ lg00AdvLow_0_48_rr_w1_1 ++
      lg00AdvLow_0_48_rr_w1_2 ++ lg00AdvLow_0_48_rr_w1_3 ++ lg00AdvLow_0_48_rr_w1_4 ++
      lg00AdvLow_0_48_rr_w1_5 ++ lg00AdvLow_0_48_rr_w1_6), (lg00AdvLow_0_48_rr_w2_0 ++
      lg00AdvLow_0_48_rr_w2_1 ++ lg00AdvLow_0_48_rr_w2_2 ++ lg00AdvLow_0_48_rr_w2_3 ++
      lg00AdvLow_0_48_rr_w2_4 ++ lg00AdvLow_0_48_rr_w2_5 ++ lg00AdvLow_0_48_rr_w2_6)]

noncomputable def lg00AdvLow_0_66_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [89, 1], 250, 32⟩
  lb := ⟨[-17, -22], [35, 45], [89, 1], 250, 32⟩
  target := ⟨[-9, -11], [19, 23], [89, 1], 250, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_66_rr_w0_0 ++ lg00AdvLow_0_66_rr_w0_1 ++ lg00AdvLow_0_66_rr_w0_2 ++
      lg00AdvLow_0_66_rr_w0_3 ++ lg00AdvLow_0_66_rr_w0_4 ++ lg00AdvLow_0_66_rr_w0_5 ++
      lg00AdvLow_0_66_rr_w0_6), (lg00AdvLow_0_66_rr_w1_0 ++ lg00AdvLow_0_66_rr_w1_1 ++
      lg00AdvLow_0_66_rr_w1_2 ++ lg00AdvLow_0_66_rr_w1_3 ++ lg00AdvLow_0_66_rr_w1_4 ++
      lg00AdvLow_0_66_rr_w1_5 ++ lg00AdvLow_0_66_rr_w1_6), (lg00AdvLow_0_66_rr_w2_0 ++
      lg00AdvLow_0_66_rr_w2_1 ++ lg00AdvLow_0_66_rr_w2_2 ++ lg00AdvLow_0_66_rr_w2_3 ++
      lg00AdvLow_0_66_rr_w2_4 ++ lg00AdvLow_0_66_rr_w2_5 ++ lg00AdvLow_0_66_rr_w2_6)]

noncomputable def lg00AdvLow_1_1_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-20, -21], [37, 47], [113, 1], 269, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_1_0_ir_w0_0 ++ lg00AdvLow_1_1_0_ir_w0_1 ++ lg00AdvLow_1_1_0_ir_w0_2 ++
      lg00AdvLow_1_1_0_ir_w0_3 ++ lg00AdvLow_1_1_0_ir_w0_4 ++ lg00AdvLow_1_1_0_ir_w0_5 ++
      lg00AdvLow_1_1_0_ir_w0_6 ++ lg00AdvLow_1_1_0_ir_w0_7 ++ lg00AdvLow_1_1_0_ir_w0_8),
      (lg00AdvLow_1_1_0_ir_w1_0 ++ lg00AdvLow_1_1_0_ir_w1_1 ++ lg00AdvLow_1_1_0_ir_w1_2 ++
      lg00AdvLow_1_1_0_ir_w1_3 ++ lg00AdvLow_1_1_0_ir_w1_4 ++ lg00AdvLow_1_1_0_ir_w1_5 ++
      lg00AdvLow_1_1_0_ir_w1_6 ++ lg00AdvLow_1_1_0_ir_w1_7 ++ lg00AdvLow_1_1_0_ir_w1_8),
      (lg00AdvLow_1_1_0_ir_w2_0 ++ lg00AdvLow_1_1_0_ir_w2_1 ++ lg00AdvLow_1_1_0_ir_w2_2 ++
      lg00AdvLow_1_1_0_ir_w2_3 ++ lg00AdvLow_1_1_0_ir_w2_4 ++ lg00AdvLow_1_1_0_ir_w2_5 ++
      lg00AdvLow_1_1_0_ir_w2_6 ++ lg00AdvLow_1_1_0_ir_w2_7 ++ lg00AdvLow_1_1_0_ir_w2_8)]

noncomputable def lg00AdvLow_1_1_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-20, -22], [37, 48], [113, 1], 269, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_1_1_ir_w0_0 ++ lg00AdvLow_1_1_1_ir_w0_1 ++ lg00AdvLow_1_1_1_ir_w0_2 ++
      lg00AdvLow_1_1_1_ir_w0_3 ++ lg00AdvLow_1_1_1_ir_w0_4 ++ lg00AdvLow_1_1_1_ir_w0_5 ++
      lg00AdvLow_1_1_1_ir_w0_6 ++ lg00AdvLow_1_1_1_ir_w0_7 ++ lg00AdvLow_1_1_1_ir_w0_8),
      (lg00AdvLow_1_1_1_ir_w1_0 ++ lg00AdvLow_1_1_1_ir_w1_1 ++ lg00AdvLow_1_1_1_ir_w1_2 ++
      lg00AdvLow_1_1_1_ir_w1_3 ++ lg00AdvLow_1_1_1_ir_w1_4 ++ lg00AdvLow_1_1_1_ir_w1_5 ++
      lg00AdvLow_1_1_1_ir_w1_6 ++ lg00AdvLow_1_1_1_ir_w1_7 ++ lg00AdvLow_1_1_1_ir_w1_8),
      (lg00AdvLow_1_1_1_ir_w2_0 ++ lg00AdvLow_1_1_1_ir_w2_1 ++ lg00AdvLow_1_1_1_ir_w2_2 ++
      lg00AdvLow_1_1_1_ir_w2_3 ++ lg00AdvLow_1_1_1_ir_w2_4 ++ lg00AdvLow_1_1_1_ir_w2_5 ++
      lg00AdvLow_1_1_1_ir_w2_6 ++ lg00AdvLow_1_1_1_ir_w2_7 ++ lg00AdvLow_1_1_1_ir_w2_8)]

noncomputable def lg00AdvLow_0_146_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 236, 32⟩
  lb := ⟨[-20, -24], [41, 49], [67, 1], 236, 32⟩
  target := ⟨[-5, -9], [11, 19], [67, 1], 236, 32⟩
  scale := 207
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_146_ri_w0_0 ++ lg00AdvLow_0_146_ri_w0_1 ++ lg00AdvLow_0_146_ri_w0_2 ++
      lg00AdvLow_0_146_ri_w0_3 ++ lg00AdvLow_0_146_ri_w0_4), (lg00AdvLow_0_146_ri_w1_0 ++
      lg00AdvLow_0_146_ri_w1_1 ++ lg00AdvLow_0_146_ri_w1_2 ++ lg00AdvLow_0_146_ri_w1_3 ++
      lg00AdvLow_0_146_ri_w1_4)]

noncomputable def lg00AdvLow_0_147_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 247, 32⟩
  lb := ⟨[-20, -24], [41, 49], [93, 1], 247, 32⟩
  target := ⟨[-7, -11], [15, 23], [93, 1], 247, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_147_rr_w0_0 ++ lg00AdvLow_0_147_rr_w0_1 ++ lg00AdvLow_0_147_rr_w0_2 ++
      lg00AdvLow_0_147_rr_w0_3 ++ lg00AdvLow_0_147_rr_w0_4 ++ lg00AdvLow_0_147_rr_w0_5 ++
      lg00AdvLow_0_147_rr_w0_6), (lg00AdvLow_0_147_rr_w1_0 ++ lg00AdvLow_0_147_rr_w1_1 ++
      lg00AdvLow_0_147_rr_w1_2 ++ lg00AdvLow_0_147_rr_w1_3 ++ lg00AdvLow_0_147_rr_w1_4 ++
      lg00AdvLow_0_147_rr_w1_5 ++ lg00AdvLow_0_147_rr_w1_6), (lg00AdvLow_0_147_rr_w2_0 ++
      lg00AdvLow_0_147_rr_w2_1 ++ lg00AdvLow_0_147_rr_w2_2 ++ lg00AdvLow_0_147_rr_w2_3 ++
      lg00AdvLow_0_147_rr_w2_4 ++ lg00AdvLow_0_147_rr_w2_5 ++ lg00AdvLow_0_147_rr_w2_6)]

noncomputable def lg00AdvLow_0_148_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 237, 32⟩
  lb := ⟨[-20, -24], [41, 49], [67, 1], 237, 32⟩
  target := ⟨[-6, -10], [13, 21], [67, 1], 237, 32⟩
  scale := 207
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_148_rr_w0_0 ++ lg00AdvLow_0_148_rr_w0_1 ++ lg00AdvLow_0_148_rr_w0_2 ++
      lg00AdvLow_0_148_rr_w0_3 ++ lg00AdvLow_0_148_rr_w0_4), (lg00AdvLow_0_148_rr_w1_0 ++
      lg00AdvLow_0_148_rr_w1_1 ++ lg00AdvLow_0_148_rr_w1_2 ++ lg00AdvLow_0_148_rr_w1_3 ++
      lg00AdvLow_0_148_rr_w1_4)]

noncomputable def lg00AdvLow_0_149_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 241, 32⟩
  lb := ⟨[-20, -24], [41, 49], [93, 1], 241, 32⟩
  target := ⟨[-7, -12], [15, 25], [93, 1], 241, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_149_ri_w0_0 ++ lg00AdvLow_0_149_ri_w0_1 ++ lg00AdvLow_0_149_ri_w0_2 ++
      lg00AdvLow_0_149_ri_w0_3 ++ lg00AdvLow_0_149_ri_w0_4 ++ lg00AdvLow_0_149_ri_w0_5 ++
      lg00AdvLow_0_149_ri_w0_6), (lg00AdvLow_0_149_ri_w1_0 ++ lg00AdvLow_0_149_ri_w1_1 ++
      lg00AdvLow_0_149_ri_w1_2 ++ lg00AdvLow_0_149_ri_w1_3 ++ lg00AdvLow_0_149_ri_w1_4 ++
      lg00AdvLow_0_149_ri_w1_5 ++ lg00AdvLow_0_149_ri_w1_6), (lg00AdvLow_0_149_ri_w2_0 ++
      lg00AdvLow_0_149_ri_w2_1 ++ lg00AdvLow_0_149_ri_w2_2 ++ lg00AdvLow_0_149_ri_w2_3 ++
      lg00AdvLow_0_149_ri_w2_4 ++ lg00AdvLow_0_149_ri_w2_5 ++ lg00AdvLow_0_149_ri_w2_6)]

noncomputable def lg00AdvLow_0_150_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 241, 32⟩
  lb := ⟨[-20, -24], [41, 49], [93, 1], 241, 32⟩
  target := ⟨[-7, -12], [15, 25], [93, 1], 241, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_150_ri_w0_0 ++ lg00AdvLow_0_150_ri_w0_1 ++ lg00AdvLow_0_150_ri_w0_2 ++
      lg00AdvLow_0_150_ri_w0_3 ++ lg00AdvLow_0_150_ri_w0_4 ++ lg00AdvLow_0_150_ri_w0_5 ++
      lg00AdvLow_0_150_ri_w0_6), (lg00AdvLow_0_150_ri_w1_0 ++ lg00AdvLow_0_150_ri_w1_1 ++
      lg00AdvLow_0_150_ri_w1_2 ++ lg00AdvLow_0_150_ri_w1_3 ++ lg00AdvLow_0_150_ri_w1_4 ++
      lg00AdvLow_0_150_ri_w1_5 ++ lg00AdvLow_0_150_ri_w1_6), (lg00AdvLow_0_150_ri_w2_0 ++
      lg00AdvLow_0_150_ri_w2_1 ++ lg00AdvLow_0_150_ri_w2_2 ++ lg00AdvLow_0_150_ri_w2_3 ++
      lg00AdvLow_0_150_ri_w2_4 ++ lg00AdvLow_0_150_ri_w2_5 ++ lg00AdvLow_0_150_ri_w2_6)]

noncomputable def lg00AdvLow_0_179_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [89, 1], 250, 32⟩
  lb := ⟨[-17, -22], [35, 45], [89, 1], 250, 32⟩
  target := ⟨[-9, -11], [19, 23], [89, 1], 250, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_179_rr_w0_0 ++ lg00AdvLow_0_179_rr_w0_1 ++ lg00AdvLow_0_179_rr_w0_2 ++
      lg00AdvLow_0_179_rr_w0_3 ++ lg00AdvLow_0_179_rr_w0_4 ++ lg00AdvLow_0_179_rr_w0_5 ++
      lg00AdvLow_0_179_rr_w0_6), (lg00AdvLow_0_179_rr_w1_0 ++ lg00AdvLow_0_179_rr_w1_1 ++
      lg00AdvLow_0_179_rr_w1_2 ++ lg00AdvLow_0_179_rr_w1_3 ++ lg00AdvLow_0_179_rr_w1_4 ++
      lg00AdvLow_0_179_rr_w1_5 ++ lg00AdvLow_0_179_rr_w1_6), (lg00AdvLow_0_179_rr_w2_0 ++
      lg00AdvLow_0_179_rr_w2_1 ++ lg00AdvLow_0_179_rr_w2_2 ++ lg00AdvLow_0_179_rr_w2_3 ++
      lg00AdvLow_0_179_rr_w2_4 ++ lg00AdvLow_0_179_rr_w2_5 ++ lg00AdvLow_0_179_rr_w2_6)]

noncomputable def lg00AdvLow_0_186_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [63, 1], 238, 32⟩
  lb := ⟨[-17, -22], [35, 45], [63, 1], 238, 32⟩
  target := ⟨[-6, -7], [13, 15], [63, 1], 238, 32⟩
  scale := 207
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_186_rr_w0_0 ++ lg00AdvLow_0_186_rr_w0_1 ++ lg00AdvLow_0_186_rr_w0_2 ++
      lg00AdvLow_0_186_rr_w0_3 ++ lg00AdvLow_0_186_rr_w0_4), (lg00AdvLow_0_186_rr_w1_0 ++
      lg00AdvLow_0_186_rr_w1_1 ++ lg00AdvLow_0_186_rr_w1_2 ++ lg00AdvLow_0_186_rr_w1_3 ++
      lg00AdvLow_0_186_rr_w1_4)]

noncomputable def lg00AdvLow_0_187_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [89, 1], 243, 32⟩
  lb := ⟨[-17, -22], [35, 45], [89, 1], 243, 32⟩
  target := ⟨[-7, -9], [15, 19], [89, 1], 243, 32⟩
  scale := 207
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_187_rr_w0_0 ++ lg00AdvLow_0_187_rr_w0_1 ++ lg00AdvLow_0_187_rr_w0_2 ++
      lg00AdvLow_0_187_rr_w0_3 ++ lg00AdvLow_0_187_rr_w0_4 ++ lg00AdvLow_0_187_rr_w0_5 ++
      lg00AdvLow_0_187_rr_w0_6), (lg00AdvLow_0_187_rr_w1_0 ++ lg00AdvLow_0_187_rr_w1_1 ++
      lg00AdvLow_0_187_rr_w1_2 ++ lg00AdvLow_0_187_rr_w1_3 ++ lg00AdvLow_0_187_rr_w1_4 ++
      lg00AdvLow_0_187_rr_w1_5 ++ lg00AdvLow_0_187_rr_w1_6), (lg00AdvLow_0_187_rr_w2_0 ++
      lg00AdvLow_0_187_rr_w2_1 ++ lg00AdvLow_0_187_rr_w2_2 ++ lg00AdvLow_0_187_rr_w2_3 ++
      lg00AdvLow_0_187_rr_w2_4 ++ lg00AdvLow_0_187_rr_w2_5 ++ lg00AdvLow_0_187_rr_w2_6)]

noncomputable def lg00AdvLow_1_2_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [115, 1], 269, 32⟩
  lb := ⟨[-27, -30], [51, 65], [115, 1], 269, 32⟩
  target := ⟨[-21, -21], [39, 48], [115, 1], 269, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_2_0_ir_w0_0 ++ lg00AdvLow_1_2_0_ir_w0_1 ++ lg00AdvLow_1_2_0_ir_w0_2 ++
      lg00AdvLow_1_2_0_ir_w0_3 ++ lg00AdvLow_1_2_0_ir_w0_4 ++ lg00AdvLow_1_2_0_ir_w0_5 ++
      lg00AdvLow_1_2_0_ir_w0_6 ++ lg00AdvLow_1_2_0_ir_w0_7 ++ lg00AdvLow_1_2_0_ir_w0_8),
      (lg00AdvLow_1_2_0_ir_w1_0 ++ lg00AdvLow_1_2_0_ir_w1_1 ++ lg00AdvLow_1_2_0_ir_w1_2 ++
      lg00AdvLow_1_2_0_ir_w1_3 ++ lg00AdvLow_1_2_0_ir_w1_4 ++ lg00AdvLow_1_2_0_ir_w1_5 ++
      lg00AdvLow_1_2_0_ir_w1_6 ++ lg00AdvLow_1_2_0_ir_w1_7 ++ lg00AdvLow_1_2_0_ir_w1_8),
      (lg00AdvLow_1_2_0_ir_w2_0 ++ lg00AdvLow_1_2_0_ir_w2_1 ++ lg00AdvLow_1_2_0_ir_w2_2 ++
      lg00AdvLow_1_2_0_ir_w2_3 ++ lg00AdvLow_1_2_0_ir_w2_4 ++ lg00AdvLow_1_2_0_ir_w2_5 ++
      lg00AdvLow_1_2_0_ir_w2_6 ++ lg00AdvLow_1_2_0_ir_w2_7 ++ lg00AdvLow_1_2_0_ir_w2_8)]

noncomputable def lg00AdvLow_1_2_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [115, 1], 269, 32⟩
  lb := ⟨[-27, -30], [51, 65], [115, 1], 269, 32⟩
  target := ⟨[-21, -22], [40, 50], [115, 1], 269, 32⟩
  scale := 203
  outLog := 196
  rounded :=
    [(lg00AdvLow_1_2_1_ir_w0_0 ++ lg00AdvLow_1_2_1_ir_w0_1 ++ lg00AdvLow_1_2_1_ir_w0_2 ++
      lg00AdvLow_1_2_1_ir_w0_3 ++ lg00AdvLow_1_2_1_ir_w0_4 ++ lg00AdvLow_1_2_1_ir_w0_5 ++
      lg00AdvLow_1_2_1_ir_w0_6 ++ lg00AdvLow_1_2_1_ir_w0_7 ++ lg00AdvLow_1_2_1_ir_w0_8),
      (lg00AdvLow_1_2_1_ir_w1_0 ++ lg00AdvLow_1_2_1_ir_w1_1 ++ lg00AdvLow_1_2_1_ir_w1_2 ++
      lg00AdvLow_1_2_1_ir_w1_3 ++ lg00AdvLow_1_2_1_ir_w1_4 ++ lg00AdvLow_1_2_1_ir_w1_5 ++
      lg00AdvLow_1_2_1_ir_w1_6 ++ lg00AdvLow_1_2_1_ir_w1_7 ++ lg00AdvLow_1_2_1_ir_w1_8),
      (lg00AdvLow_1_2_1_ir_w2_0 ++ lg00AdvLow_1_2_1_ir_w2_1 ++ lg00AdvLow_1_2_1_ir_w2_2 ++
      lg00AdvLow_1_2_1_ir_w2_3 ++ lg00AdvLow_1_2_1_ir_w2_4 ++ lg00AdvLow_1_2_1_ir_w2_5 ++
      lg00AdvLow_1_2_1_ir_w2_6 ++ lg00AdvLow_1_2_1_ir_w2_7 ++ lg00AdvLow_1_2_1_ir_w2_8)]

noncomputable def lg00AdvLow_0_310_ri : PackedAdvice where
  la := ⟨[-4, -5], [9, 11], [59, 1], 238, 32⟩
  lb := ⟨[-21, -24], [43, 49], [59, 1], 238, 32⟩
  target := ⟨[-6, -9], [13, 19], [59, 1], 238, 32⟩
  scale := 206
  outLog := 201
  rounded :=
    [(lg00AdvLow_0_310_ri_w0_0 ++ lg00AdvLow_0_310_ri_w0_1 ++ lg00AdvLow_0_310_ri_w0_2 ++
      lg00AdvLow_0_310_ri_w0_3 ++ lg00AdvLow_0_310_ri_w0_4), (lg00AdvLow_0_310_ri_w1_0 ++
      lg00AdvLow_0_310_ri_w1_1 ++ lg00AdvLow_0_310_ri_w1_2 ++ lg00AdvLow_0_310_ri_w1_3 ++
      lg00AdvLow_0_310_ri_w1_4)]

noncomputable def lg00AdvLow_0_311_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 244, 32⟩
  lb := ⟨[-21, -24], [43, 49], [67, 1], 244, 32⟩
  target := ⟨[-7, -11], [15, 23], [67, 1], 244, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_311_rr_w0_0 ++ lg00AdvLow_0_311_rr_w0_1 ++ lg00AdvLow_0_311_rr_w0_2 ++
      lg00AdvLow_0_311_rr_w0_3 ++ lg00AdvLow_0_311_rr_w0_4), (lg00AdvLow_0_311_rr_w1_0 ++
      lg00AdvLow_0_311_rr_w1_1 ++ lg00AdvLow_0_311_rr_w1_2 ++ lg00AdvLow_0_311_rr_w1_3 ++
      lg00AdvLow_0_311_rr_w1_4)]

noncomputable def lg00AdvLow_0_312_rr : PackedAdvice where
  la := ⟨[-4, -5], [9, 11], [59, 1], 239, 32⟩
  lb := ⟨[-21, -24], [43, 49], [59, 1], 239, 32⟩
  target := ⟨[-6, -10], [13, 21], [59, 1], 239, 32⟩
  scale := 206
  outLog := 201
  rounded :=
    [(lg00AdvLow_0_312_rr_w0_0 ++ lg00AdvLow_0_312_rr_w0_1 ++ lg00AdvLow_0_312_rr_w0_2 ++
      lg00AdvLow_0_312_rr_w0_3 ++ lg00AdvLow_0_312_rr_w0_4), (lg00AdvLow_0_312_rr_w1_0 ++
      lg00AdvLow_0_312_rr_w1_1 ++ lg00AdvLow_0_312_rr_w1_2 ++ lg00AdvLow_0_312_rr_w1_3 ++
      lg00AdvLow_0_312_rr_w1_4)]

noncomputable def lg00AdvLow_0_313_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 243, 32⟩
  lb := ⟨[-21, -24], [43, 49], [67, 1], 243, 32⟩
  target := ⟨[-7, -12], [15, 25], [67, 1], 243, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_313_ri_w0_0 ++ lg00AdvLow_0_313_ri_w0_1 ++ lg00AdvLow_0_313_ri_w0_2 ++
      lg00AdvLow_0_313_ri_w0_3 ++ lg00AdvLow_0_313_ri_w0_4), (lg00AdvLow_0_313_ri_w1_0 ++
      lg00AdvLow_0_313_ri_w1_1 ++ lg00AdvLow_0_313_ri_w1_2 ++ lg00AdvLow_0_313_ri_w1_3 ++
      lg00AdvLow_0_313_ri_w1_4)]

noncomputable def lg00AdvLow_0_314_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 243, 32⟩
  lb := ⟨[-21, -24], [43, 49], [67, 1], 243, 32⟩
  target := ⟨[-7, -12], [15, 25], [67, 1], 243, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_314_ri_w0_0 ++ lg00AdvLow_0_314_ri_w0_1 ++ lg00AdvLow_0_314_ri_w0_2 ++
      lg00AdvLow_0_314_ri_w0_3 ++ lg00AdvLow_0_314_ri_w0_4), (lg00AdvLow_0_314_ri_w1_0 ++
      lg00AdvLow_0_314_ri_w1_1 ++ lg00AdvLow_0_314_ri_w1_2 ++ lg00AdvLow_0_314_ri_w1_3 ++
      lg00AdvLow_0_314_ri_w1_4)]

noncomputable def lg00AdvLow_0_315_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 250, 32⟩
  lb := ⟨[-21, -24], [43, 49], [93, 1], 250, 32⟩
  target := ⟨[-8, -15], [17, 31], [93, 1], 250, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_315_rr_w0_0 ++ lg00AdvLow_0_315_rr_w0_1 ++ lg00AdvLow_0_315_rr_w0_2 ++
      lg00AdvLow_0_315_rr_w0_3 ++ lg00AdvLow_0_315_rr_w0_4 ++ lg00AdvLow_0_315_rr_w0_5 ++
      lg00AdvLow_0_315_rr_w0_6), (lg00AdvLow_0_315_rr_w1_0 ++ lg00AdvLow_0_315_rr_w1_1 ++
      lg00AdvLow_0_315_rr_w1_2 ++ lg00AdvLow_0_315_rr_w1_3 ++ lg00AdvLow_0_315_rr_w1_4 ++
      lg00AdvLow_0_315_rr_w1_5 ++ lg00AdvLow_0_315_rr_w1_6), (lg00AdvLow_0_315_rr_w2_0 ++
      lg00AdvLow_0_315_rr_w2_1 ++ lg00AdvLow_0_315_rr_w2_2 ++ lg00AdvLow_0_315_rr_w2_3 ++
      lg00AdvLow_0_315_rr_w2_4 ++ lg00AdvLow_0_315_rr_w2_5 ++ lg00AdvLow_0_315_rr_w2_6)]

noncomputable def lg00AdvLow_1_11_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [97, 1], 265, 32⟩
  lb := ⟨[-20, -21], [42, 47], [97, 1], 265, 32⟩
  target := ⟨[-15, -16], [32, 35], [97, 1], 265, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_11_0_ir_w0_0 ++ lg00AdvLow_1_11_0_ir_w0_1 ++ lg00AdvLow_1_11_0_ir_w0_2 ++
      lg00AdvLow_1_11_0_ir_w0_3 ++ lg00AdvLow_1_11_0_ir_w0_4 ++ lg00AdvLow_1_11_0_ir_w0_5 ++
      lg00AdvLow_1_11_0_ir_w0_6), (lg00AdvLow_1_11_0_ir_w1_0 ++ lg00AdvLow_1_11_0_ir_w1_1 ++
      lg00AdvLow_1_11_0_ir_w1_2 ++ lg00AdvLow_1_11_0_ir_w1_3 ++ lg00AdvLow_1_11_0_ir_w1_4 ++
      lg00AdvLow_1_11_0_ir_w1_5 ++ lg00AdvLow_1_11_0_ir_w1_6), (lg00AdvLow_1_11_0_ir_w2_0 ++
      lg00AdvLow_1_11_0_ir_w2_1 ++ lg00AdvLow_1_11_0_ir_w2_2 ++ lg00AdvLow_1_11_0_ir_w2_3 ++
      lg00AdvLow_1_11_0_ir_w2_4 ++ lg00AdvLow_1_11_0_ir_w2_5 ++ lg00AdvLow_1_11_0_ir_w2_6)]

noncomputable def lg00AdvLow_1_11_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [97, 1], 265, 32⟩
  lb := ⟨[-20, -21], [42, 47], [97, 1], 265, 32⟩
  target := ⟨[-15, -16], [31, 36], [97, 1], 265, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_11_1_ir_w0_0 ++ lg00AdvLow_1_11_1_ir_w0_1 ++ lg00AdvLow_1_11_1_ir_w0_2 ++
      lg00AdvLow_1_11_1_ir_w0_3 ++ lg00AdvLow_1_11_1_ir_w0_4 ++ lg00AdvLow_1_11_1_ir_w0_5 ++
      lg00AdvLow_1_11_1_ir_w0_6), (lg00AdvLow_1_11_1_ir_w1_0 ++ lg00AdvLow_1_11_1_ir_w1_1 ++
      lg00AdvLow_1_11_1_ir_w1_2 ++ lg00AdvLow_1_11_1_ir_w1_3 ++ lg00AdvLow_1_11_1_ir_w1_4 ++
      lg00AdvLow_1_11_1_ir_w1_5 ++ lg00AdvLow_1_11_1_ir_w1_6), (lg00AdvLow_1_11_1_ir_w2_0 ++
      lg00AdvLow_1_11_1_ir_w2_1 ++ lg00AdvLow_1_11_1_ir_w2_2 ++ lg00AdvLow_1_11_1_ir_w2_3 ++
      lg00AdvLow_1_11_1_ir_w2_4 ++ lg00AdvLow_1_11_1_ir_w2_5 ++ lg00AdvLow_1_11_1_ir_w2_6)]

noncomputable def lg00AdvLow_0_381_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [88, 1], 214, 32⟩
  lb := ⟨[-22, -21], [45, 44], [88, 1], 214, 32⟩
  target := ⟨[-2, 0], [5, 1], [88, 1], 214, 32⟩
  scale := 213
  outLog := 176
  rounded :=
    [(lg00AdvLow_0_381_ri_w0_0 ++ lg00AdvLow_0_381_ri_w0_1 ++ lg00AdvLow_0_381_ri_w0_2 ++
      lg00AdvLow_0_381_ri_w0_3 ++ lg00AdvLow_0_381_ri_w0_4 ++ lg00AdvLow_0_381_ri_w0_5 ++
      lg00AdvLow_0_381_ri_w0_6), (lg00AdvLow_0_381_ri_w1_0 ++ lg00AdvLow_0_381_ri_w1_1 ++
      lg00AdvLow_0_381_ri_w1_2 ++ lg00AdvLow_0_381_ri_w1_3 ++ lg00AdvLow_0_381_ri_w1_4 ++
      lg00AdvLow_0_381_ri_w1_5 ++ lg00AdvLow_0_381_ri_w1_6), (lg00AdvLow_0_381_ri_w2_0 ++
      lg00AdvLow_0_381_ri_w2_1 ++ lg00AdvLow_0_381_ri_w2_2 ++ lg00AdvLow_0_381_ri_w2_3 ++
      lg00AdvLow_0_381_ri_w2_4 ++ lg00AdvLow_0_381_ri_w2_5 ++ lg00AdvLow_0_381_ri_w2_6)]

noncomputable def lg00AdvLow_0_383_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [87, 1], 214, 32⟩
  lb := ⟨[-22, -21], [45, 43], [87, 1], 214, 32⟩
  target := ⟨[-2, 0], [5, 1], [87, 1], 214, 32⟩
  scale := 213
  outLog := 177
  rounded :=
    [(lg00AdvLow_0_383_rr_w0_0 ++ lg00AdvLow_0_383_rr_w0_1 ++ lg00AdvLow_0_383_rr_w0_2 ++
      lg00AdvLow_0_383_rr_w0_3 ++ lg00AdvLow_0_383_rr_w0_4 ++ lg00AdvLow_0_383_rr_w0_5 ++
      lg00AdvLow_0_383_rr_w0_6), (lg00AdvLow_0_383_rr_w1_0 ++ lg00AdvLow_0_383_rr_w1_1 ++
      lg00AdvLow_0_383_rr_w1_2 ++ lg00AdvLow_0_383_rr_w1_3 ++ lg00AdvLow_0_383_rr_w1_4 ++
      lg00AdvLow_0_383_rr_w1_5 ++ lg00AdvLow_0_383_rr_w1_6), (lg00AdvLow_0_383_rr_w2_0 ++
      lg00AdvLow_0_383_rr_w2_1 ++ lg00AdvLow_0_383_rr_w2_2 ++ lg00AdvLow_0_383_rr_w2_3 ++
      lg00AdvLow_0_383_rr_w2_4 ++ lg00AdvLow_0_383_rr_w2_5 ++ lg00AdvLow_0_383_rr_w2_6)]

noncomputable def lg00AdvLow_0_405_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [89, 1], 251, 32⟩
  lb := ⟨[-17, -22], [35, 45], [89, 1], 251, 32⟩
  target := ⟨[-9, -11], [19, 23], [89, 1], 251, 32⟩
  scale := 206
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_405_rr_w0_0 ++ lg00AdvLow_0_405_rr_w0_1 ++ lg00AdvLow_0_405_rr_w0_2 ++
      lg00AdvLow_0_405_rr_w0_3 ++ lg00AdvLow_0_405_rr_w0_4 ++ lg00AdvLow_0_405_rr_w0_5 ++
      lg00AdvLow_0_405_rr_w0_6), (lg00AdvLow_0_405_rr_w1_0 ++ lg00AdvLow_0_405_rr_w1_1 ++
      lg00AdvLow_0_405_rr_w1_2 ++ lg00AdvLow_0_405_rr_w1_3 ++ lg00AdvLow_0_405_rr_w1_4 ++
      lg00AdvLow_0_405_rr_w1_5 ++ lg00AdvLow_0_405_rr_w1_6), (lg00AdvLow_0_405_rr_w2_0 ++
      lg00AdvLow_0_405_rr_w2_1 ++ lg00AdvLow_0_405_rr_w2_2 ++ lg00AdvLow_0_405_rr_w2_3 ++
      lg00AdvLow_0_405_rr_w2_4 ++ lg00AdvLow_0_405_rr_w2_5 ++ lg00AdvLow_0_405_rr_w2_6)]

noncomputable def lg00AdvLow_1_10_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [109, 1], 268, 32⟩
  lb := ⟨[-22, -30], [47, 59], [109, 1], 268, 32⟩
  target := ⟨[-15, -23], [34, 42], [109, 1], 268, 32⟩
  scale := 204
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_10_0_ir_w0_0 ++ lg00AdvLow_1_10_0_ir_w0_1 ++ lg00AdvLow_1_10_0_ir_w0_2 ++
      lg00AdvLow_1_10_0_ir_w0_3 ++ lg00AdvLow_1_10_0_ir_w0_4 ++ lg00AdvLow_1_10_0_ir_w0_5 ++
      lg00AdvLow_1_10_0_ir_w0_6 ++ lg00AdvLow_1_10_0_ir_w0_7), (lg00AdvLow_1_10_0_ir_w1_0 ++
      lg00AdvLow_1_10_0_ir_w1_1 ++ lg00AdvLow_1_10_0_ir_w1_2 ++ lg00AdvLow_1_10_0_ir_w1_3 ++
      lg00AdvLow_1_10_0_ir_w1_4 ++ lg00AdvLow_1_10_0_ir_w1_5 ++ lg00AdvLow_1_10_0_ir_w1_6 ++
      lg00AdvLow_1_10_0_ir_w1_7), (lg00AdvLow_1_10_0_ir_w2_0 ++ lg00AdvLow_1_10_0_ir_w2_1 ++
      lg00AdvLow_1_10_0_ir_w2_2 ++ lg00AdvLow_1_10_0_ir_w2_3 ++ lg00AdvLow_1_10_0_ir_w2_4 ++
      lg00AdvLow_1_10_0_ir_w2_5 ++ lg00AdvLow_1_10_0_ir_w2_6 ++ lg00AdvLow_1_10_0_ir_w2_7)]

noncomputable def lg00AdvLow_1_10_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [109, 1], 268, 32⟩
  lb := ⟨[-22, -30], [47, 59], [109, 1], 268, 32⟩
  target := ⟨[-15, -23], [34, 42], [109, 1], 268, 32⟩
  scale := 203
  outLog := 198
  rounded :=
    [(lg00AdvLow_1_10_1_ir_w0_0 ++ lg00AdvLow_1_10_1_ir_w0_1 ++ lg00AdvLow_1_10_1_ir_w0_2 ++
      lg00AdvLow_1_10_1_ir_w0_3 ++ lg00AdvLow_1_10_1_ir_w0_4 ++ lg00AdvLow_1_10_1_ir_w0_5 ++
      lg00AdvLow_1_10_1_ir_w0_6 ++ lg00AdvLow_1_10_1_ir_w0_7), (lg00AdvLow_1_10_1_ir_w1_0 ++
      lg00AdvLow_1_10_1_ir_w1_1 ++ lg00AdvLow_1_10_1_ir_w1_2 ++ lg00AdvLow_1_10_1_ir_w1_3 ++
      lg00AdvLow_1_10_1_ir_w1_4 ++ lg00AdvLow_1_10_1_ir_w1_5 ++ lg00AdvLow_1_10_1_ir_w1_6 ++
      lg00AdvLow_1_10_1_ir_w1_7), (lg00AdvLow_1_10_1_ir_w2_0 ++ lg00AdvLow_1_10_1_ir_w2_1 ++
      lg00AdvLow_1_10_1_ir_w2_2 ++ lg00AdvLow_1_10_1_ir_w2_3 ++ lg00AdvLow_1_10_1_ir_w2_4 ++
      lg00AdvLow_1_10_1_ir_w2_5 ++ lg00AdvLow_1_10_1_ir_w2_6 ++ lg00AdvLow_1_10_1_ir_w2_7)]

noncomputable def lg00AdvLow_1_12_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-24, -28], [48, 60], [110, 1], 268, 32⟩
  target := ⟨[-19, -20], [36, 44], [110, 1], 268, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_12_0_ir_w0_0 ++ lg00AdvLow_1_12_0_ir_w0_1 ++ lg00AdvLow_1_12_0_ir_w0_2 ++
      lg00AdvLow_1_12_0_ir_w0_3 ++ lg00AdvLow_1_12_0_ir_w0_4 ++ lg00AdvLow_1_12_0_ir_w0_5 ++
      lg00AdvLow_1_12_0_ir_w0_6 ++ lg00AdvLow_1_12_0_ir_w0_7), (lg00AdvLow_1_12_0_ir_w1_0 ++
      lg00AdvLow_1_12_0_ir_w1_1 ++ lg00AdvLow_1_12_0_ir_w1_2 ++ lg00AdvLow_1_12_0_ir_w1_3 ++
      lg00AdvLow_1_12_0_ir_w1_4 ++ lg00AdvLow_1_12_0_ir_w1_5 ++ lg00AdvLow_1_12_0_ir_w1_6 ++
      lg00AdvLow_1_12_0_ir_w1_7), (lg00AdvLow_1_12_0_ir_w2_0 ++ lg00AdvLow_1_12_0_ir_w2_1 ++
      lg00AdvLow_1_12_0_ir_w2_2 ++ lg00AdvLow_1_12_0_ir_w2_3 ++ lg00AdvLow_1_12_0_ir_w2_4 ++
      lg00AdvLow_1_12_0_ir_w2_5 ++ lg00AdvLow_1_12_0_ir_w2_6 ++ lg00AdvLow_1_12_0_ir_w2_7)]

noncomputable def lg00AdvLow_1_12_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [110, 1], 268, 32⟩
  lb := ⟨[-24, -28], [48, 60], [110, 1], 268, 32⟩
  target := ⟨[-19, -20], [36, 45], [110, 1], 268, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_12_1_ir_w0_0 ++ lg00AdvLow_1_12_1_ir_w0_1 ++ lg00AdvLow_1_12_1_ir_w0_2 ++
      lg00AdvLow_1_12_1_ir_w0_3 ++ lg00AdvLow_1_12_1_ir_w0_4 ++ lg00AdvLow_1_12_1_ir_w0_5 ++
      lg00AdvLow_1_12_1_ir_w0_6 ++ lg00AdvLow_1_12_1_ir_w0_7), (lg00AdvLow_1_12_1_ir_w1_0 ++
      lg00AdvLow_1_12_1_ir_w1_1 ++ lg00AdvLow_1_12_1_ir_w1_2 ++ lg00AdvLow_1_12_1_ir_w1_3 ++
      lg00AdvLow_1_12_1_ir_w1_4 ++ lg00AdvLow_1_12_1_ir_w1_5 ++ lg00AdvLow_1_12_1_ir_w1_6 ++
      lg00AdvLow_1_12_1_ir_w1_7), (lg00AdvLow_1_12_1_ir_w2_0 ++ lg00AdvLow_1_12_1_ir_w2_1 ++
      lg00AdvLow_1_12_1_ir_w2_2 ++ lg00AdvLow_1_12_1_ir_w2_3 ++ lg00AdvLow_1_12_1_ir_w2_4 ++
      lg00AdvLow_1_12_1_ir_w2_5 ++ lg00AdvLow_1_12_1_ir_w2_6 ++ lg00AdvLow_1_12_1_ir_w2_7)]

noncomputable def lg00AdvLow_0_744_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 237, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 237, 32⟩
  target := ⟨[-7, -9], [17, 18], [67, 1], 237, 32⟩
  scale := 207
  outLog := 199
  rounded :=
    [(lg00AdvLow_0_744_ri_w0_0 ++ lg00AdvLow_0_744_ri_w0_1 ++ lg00AdvLow_0_744_ri_w0_2 ++
      lg00AdvLow_0_744_ri_w0_3 ++ lg00AdvLow_0_744_ri_w0_4), (lg00AdvLow_0_744_ri_w1_0 ++
      lg00AdvLow_0_744_ri_w1_1 ++ lg00AdvLow_0_744_ri_w1_2 ++ lg00AdvLow_0_744_ri_w1_3 ++
      lg00AdvLow_0_744_ri_w1_4)]

noncomputable def lg00AdvLow_0_745_ri : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 239, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 239, 32⟩
  target := ⟨[-7, -9], [15, 19], [67, 1], 239, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_745_ri_w0_0 ++ lg00AdvLow_0_745_ri_w0_1 ++ lg00AdvLow_0_745_ri_w0_2 ++
      lg00AdvLow_0_745_ri_w0_3 ++ lg00AdvLow_0_745_ri_w0_4), (lg00AdvLow_0_745_ri_w1_0 ++
      lg00AdvLow_0_745_ri_w1_1 ++ lg00AdvLow_0_745_ri_w1_2 ++ lg00AdvLow_0_745_ri_w1_3 ++
      lg00AdvLow_0_745_ri_w1_4)]

noncomputable def lg00AdvLow_0_746_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 245, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 245, 32⟩
  target := ⟨[-8, -11], [18, 22], [93, 1], 245, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_746_rr_w0_0 ++ lg00AdvLow_0_746_rr_w0_1 ++ lg00AdvLow_0_746_rr_w0_2 ++
      lg00AdvLow_0_746_rr_w0_3 ++ lg00AdvLow_0_746_rr_w0_4 ++ lg00AdvLow_0_746_rr_w0_5 ++
      lg00AdvLow_0_746_rr_w0_6), (lg00AdvLow_0_746_rr_w1_0 ++ lg00AdvLow_0_746_rr_w1_1 ++
      lg00AdvLow_0_746_rr_w1_2 ++ lg00AdvLow_0_746_rr_w1_3 ++ lg00AdvLow_0_746_rr_w1_4 ++
      lg00AdvLow_0_746_rr_w1_5 ++ lg00AdvLow_0_746_rr_w1_6), (lg00AdvLow_0_746_rr_w2_0 ++
      lg00AdvLow_0_746_rr_w2_1 ++ lg00AdvLow_0_746_rr_w2_2 ++ lg00AdvLow_0_746_rr_w2_3 ++
      lg00AdvLow_0_746_rr_w2_4 ++ lg00AdvLow_0_746_rr_w2_5 ++ lg00AdvLow_0_746_rr_w2_6)]

noncomputable def lg00AdvLow_0_747_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 246, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 246, 32⟩
  target := ⟨[-10, -13], [21, 27], [93, 1], 246, 32⟩
  scale := 206
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_747_rr_w0_0 ++ lg00AdvLow_0_747_rr_w0_1 ++ lg00AdvLow_0_747_rr_w0_2 ++
      lg00AdvLow_0_747_rr_w0_3 ++ lg00AdvLow_0_747_rr_w0_4 ++ lg00AdvLow_0_747_rr_w0_5 ++
      lg00AdvLow_0_747_rr_w0_6), (lg00AdvLow_0_747_rr_w1_0 ++ lg00AdvLow_0_747_rr_w1_1 ++
      lg00AdvLow_0_747_rr_w1_2 ++ lg00AdvLow_0_747_rr_w1_3 ++ lg00AdvLow_0_747_rr_w1_4 ++
      lg00AdvLow_0_747_rr_w1_5 ++ lg00AdvLow_0_747_rr_w1_6), (lg00AdvLow_0_747_rr_w2_0 ++
      lg00AdvLow_0_747_rr_w2_1 ++ lg00AdvLow_0_747_rr_w2_2 ++ lg00AdvLow_0_747_rr_w2_3 ++
      lg00AdvLow_0_747_rr_w2_4 ++ lg00AdvLow_0_747_rr_w2_5 ++ lg00AdvLow_0_747_rr_w2_6)]

noncomputable def lg00AdvLow_0_748_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 238, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 238, 32⟩
  target := ⟨[-7, -9], [17, 18], [67, 1], 238, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_748_rr_w0_0 ++ lg00AdvLow_0_748_rr_w0_1 ++ lg00AdvLow_0_748_rr_w0_2 ++
      lg00AdvLow_0_748_rr_w0_3 ++ lg00AdvLow_0_748_rr_w0_4), (lg00AdvLow_0_748_rr_w1_0 ++
      lg00AdvLow_0_748_rr_w1_1 ++ lg00AdvLow_0_748_rr_w1_2 ++ lg00AdvLow_0_748_rr_w1_3 ++
      lg00AdvLow_0_748_rr_w1_4)]

noncomputable def lg00AdvLow_0_749_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 238, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 238, 32⟩
  target := ⟨[-7, -9], [17, 18], [67, 1], 238, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_749_rr_w0_0 ++ lg00AdvLow_0_749_rr_w0_1 ++ lg00AdvLow_0_749_rr_w0_2 ++
      lg00AdvLow_0_749_rr_w0_3 ++ lg00AdvLow_0_749_rr_w0_4), (lg00AdvLow_0_749_rr_w1_0 ++
      lg00AdvLow_0_749_rr_w1_1 ++ lg00AdvLow_0_749_rr_w1_2 ++ lg00AdvLow_0_749_rr_w1_3 ++
      lg00AdvLow_0_749_rr_w1_4)]

noncomputable def lg00AdvLow_0_750_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 240, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 240, 32⟩
  target := ⟨[-8, -9], [18, 19], [93, 1], 240, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_750_ri_w0_0 ++ lg00AdvLow_0_750_ri_w0_1 ++ lg00AdvLow_0_750_ri_w0_2 ++
      lg00AdvLow_0_750_ri_w0_3 ++ lg00AdvLow_0_750_ri_w0_4 ++ lg00AdvLow_0_750_ri_w0_5 ++
      lg00AdvLow_0_750_ri_w0_6), (lg00AdvLow_0_750_ri_w1_0 ++ lg00AdvLow_0_750_ri_w1_1 ++
      lg00AdvLow_0_750_ri_w1_2 ++ lg00AdvLow_0_750_ri_w1_3 ++ lg00AdvLow_0_750_ri_w1_4 ++
      lg00AdvLow_0_750_ri_w1_5 ++ lg00AdvLow_0_750_ri_w1_6), (lg00AdvLow_0_750_ri_w2_0 ++
      lg00AdvLow_0_750_ri_w2_1 ++ lg00AdvLow_0_750_ri_w2_2 ++ lg00AdvLow_0_750_ri_w2_3 ++
      lg00AdvLow_0_750_ri_w2_4 ++ lg00AdvLow_0_750_ri_w2_5 ++ lg00AdvLow_0_750_ri_w2_6)]

noncomputable def lg00AdvLow_0_751_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 241, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 241, 32⟩
  target := ⟨[-10, -12], [21, 25], [93, 1], 241, 32⟩
  scale := 206
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_751_ri_w0_0 ++ lg00AdvLow_0_751_ri_w0_1 ++ lg00AdvLow_0_751_ri_w0_2 ++
      lg00AdvLow_0_751_ri_w0_3 ++ lg00AdvLow_0_751_ri_w0_4 ++ lg00AdvLow_0_751_ri_w0_5 ++
      lg00AdvLow_0_751_ri_w0_6), (lg00AdvLow_0_751_ri_w1_0 ++ lg00AdvLow_0_751_ri_w1_1 ++
      lg00AdvLow_0_751_ri_w1_2 ++ lg00AdvLow_0_751_ri_w1_3 ++ lg00AdvLow_0_751_ri_w1_4 ++
      lg00AdvLow_0_751_ri_w1_5 ++ lg00AdvLow_0_751_ri_w1_6), (lg00AdvLow_0_751_ri_w2_0 ++
      lg00AdvLow_0_751_ri_w2_1 ++ lg00AdvLow_0_751_ri_w2_2 ++ lg00AdvLow_0_751_ri_w2_3 ++
      lg00AdvLow_0_751_ri_w2_4 ++ lg00AdvLow_0_751_ri_w2_5 ++ lg00AdvLow_0_751_ri_w2_6)]

noncomputable def lg00AdvLow_0_752_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 238, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 238, 32⟩
  target := ⟨[-7, -9], [17, 18], [67, 1], 238, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_752_rr_w0_0 ++ lg00AdvLow_0_752_rr_w0_1 ++ lg00AdvLow_0_752_rr_w0_2 ++
      lg00AdvLow_0_752_rr_w0_3 ++ lg00AdvLow_0_752_rr_w0_4), (lg00AdvLow_0_752_rr_w1_0 ++
      lg00AdvLow_0_752_rr_w1_1 ++ lg00AdvLow_0_752_rr_w1_2 ++ lg00AdvLow_0_752_rr_w1_3 ++
      lg00AdvLow_0_752_rr_w1_4)]

noncomputable def lg00AdvLow_0_753_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 240, 32⟩
  lb := ⟨[-23, -24], [47, 49], [67, 1], 240, 32⟩
  target := ⟨[-7, -10], [17, 21], [67, 1], 240, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_753_rr_w0_0 ++ lg00AdvLow_0_753_rr_w0_1 ++ lg00AdvLow_0_753_rr_w0_2 ++
      lg00AdvLow_0_753_rr_w0_3 ++ lg00AdvLow_0_753_rr_w0_4), (lg00AdvLow_0_753_rr_w1_0 ++
      lg00AdvLow_0_753_rr_w1_1 ++ lg00AdvLow_0_753_rr_w1_2 ++ lg00AdvLow_0_753_rr_w1_3 ++
      lg00AdvLow_0_753_rr_w1_4)]

noncomputable def lg00AdvLow_0_754_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 243, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 243, 32⟩
  target := ⟨[-8, -11], [19, 23], [93, 1], 243, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_754_ri_w0_0 ++ lg00AdvLow_0_754_ri_w0_1 ++ lg00AdvLow_0_754_ri_w0_2 ++
      lg00AdvLow_0_754_ri_w0_3 ++ lg00AdvLow_0_754_ri_w0_4 ++ lg00AdvLow_0_754_ri_w0_5 ++
      lg00AdvLow_0_754_ri_w0_6), (lg00AdvLow_0_754_ri_w1_0 ++ lg00AdvLow_0_754_ri_w1_1 ++
      lg00AdvLow_0_754_ri_w1_2 ++ lg00AdvLow_0_754_ri_w1_3 ++ lg00AdvLow_0_754_ri_w1_4 ++
      lg00AdvLow_0_754_ri_w1_5 ++ lg00AdvLow_0_754_ri_w1_6), (lg00AdvLow_0_754_ri_w2_0 ++
      lg00AdvLow_0_754_ri_w2_1 ++ lg00AdvLow_0_754_ri_w2_2 ++ lg00AdvLow_0_754_ri_w2_3 ++
      lg00AdvLow_0_754_ri_w2_4 ++ lg00AdvLow_0_754_ri_w2_5 ++ lg00AdvLow_0_754_ri_w2_6)]

noncomputable def lg00AdvLow_0_755_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 244, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 244, 32⟩
  target := ⟨[-10, -13], [21, 27], [93, 1], 244, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_755_ri_w0_0 ++ lg00AdvLow_0_755_ri_w0_1 ++ lg00AdvLow_0_755_ri_w0_2 ++
      lg00AdvLow_0_755_ri_w0_3 ++ lg00AdvLow_0_755_ri_w0_4 ++ lg00AdvLow_0_755_ri_w0_5 ++
      lg00AdvLow_0_755_ri_w0_6), (lg00AdvLow_0_755_ri_w1_0 ++ lg00AdvLow_0_755_ri_w1_1 ++
      lg00AdvLow_0_755_ri_w1_2 ++ lg00AdvLow_0_755_ri_w1_3 ++ lg00AdvLow_0_755_ri_w1_4 ++
      lg00AdvLow_0_755_ri_w1_5 ++ lg00AdvLow_0_755_ri_w1_6), (lg00AdvLow_0_755_ri_w2_0 ++
      lg00AdvLow_0_755_ri_w2_1 ++ lg00AdvLow_0_755_ri_w2_2 ++ lg00AdvLow_0_755_ri_w2_3 ++
      lg00AdvLow_0_755_ri_w2_4 ++ lg00AdvLow_0_755_ri_w2_5 ++ lg00AdvLow_0_755_ri_w2_6)]

noncomputable def lg00AdvLow_0_756_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 240, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 240, 32⟩
  target := ⟨[-8, -9], [18, 19], [93, 1], 240, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_756_ri_w0_0 ++ lg00AdvLow_0_756_ri_w0_1 ++ lg00AdvLow_0_756_ri_w0_2 ++
      lg00AdvLow_0_756_ri_w0_3 ++ lg00AdvLow_0_756_ri_w0_4 ++ lg00AdvLow_0_756_ri_w0_5 ++
      lg00AdvLow_0_756_ri_w0_6), (lg00AdvLow_0_756_ri_w1_0 ++ lg00AdvLow_0_756_ri_w1_1 ++
      lg00AdvLow_0_756_ri_w1_2 ++ lg00AdvLow_0_756_ri_w1_3 ++ lg00AdvLow_0_756_ri_w1_4 ++
      lg00AdvLow_0_756_ri_w1_5 ++ lg00AdvLow_0_756_ri_w1_6), (lg00AdvLow_0_756_ri_w2_0 ++
      lg00AdvLow_0_756_ri_w2_1 ++ lg00AdvLow_0_756_ri_w2_2 ++ lg00AdvLow_0_756_ri_w2_3 ++
      lg00AdvLow_0_756_ri_w2_4 ++ lg00AdvLow_0_756_ri_w2_5 ++ lg00AdvLow_0_756_ri_w2_6)]

noncomputable def lg00AdvLow_0_757_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 243, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 243, 32⟩
  target := ⟨[-8, -11], [19, 23], [93, 1], 243, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_757_ri_w0_0 ++ lg00AdvLow_0_757_ri_w0_1 ++ lg00AdvLow_0_757_ri_w0_2 ++
      lg00AdvLow_0_757_ri_w0_3 ++ lg00AdvLow_0_757_ri_w0_4 ++ lg00AdvLow_0_757_ri_w0_5 ++
      lg00AdvLow_0_757_ri_w0_6), (lg00AdvLow_0_757_ri_w1_0 ++ lg00AdvLow_0_757_ri_w1_1 ++
      lg00AdvLow_0_757_ri_w1_2 ++ lg00AdvLow_0_757_ri_w1_3 ++ lg00AdvLow_0_757_ri_w1_4 ++
      lg00AdvLow_0_757_ri_w1_5 ++ lg00AdvLow_0_757_ri_w1_6), (lg00AdvLow_0_757_ri_w2_0 ++
      lg00AdvLow_0_757_ri_w2_1 ++ lg00AdvLow_0_757_ri_w2_2 ++ lg00AdvLow_0_757_ri_w2_3 ++
      lg00AdvLow_0_757_ri_w2_4 ++ lg00AdvLow_0_757_ri_w2_5 ++ lg00AdvLow_0_757_ri_w2_6)]

noncomputable def lg00AdvLow_0_759_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 241, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 241, 32⟩
  target := ⟨[-10, -12], [21, 25], [93, 1], 241, 32⟩
  scale := 206
  outLog := 197
  rounded :=
    [(lg00AdvLow_0_759_ri_w0_0 ++ lg00AdvLow_0_759_ri_w0_1 ++ lg00AdvLow_0_759_ri_w0_2 ++
      lg00AdvLow_0_759_ri_w0_3 ++ lg00AdvLow_0_759_ri_w0_4 ++ lg00AdvLow_0_759_ri_w0_5 ++
      lg00AdvLow_0_759_ri_w0_6), (lg00AdvLow_0_759_ri_w1_0 ++ lg00AdvLow_0_759_ri_w1_1 ++
      lg00AdvLow_0_759_ri_w1_2 ++ lg00AdvLow_0_759_ri_w1_3 ++ lg00AdvLow_0_759_ri_w1_4 ++
      lg00AdvLow_0_759_ri_w1_5 ++ lg00AdvLow_0_759_ri_w1_6), (lg00AdvLow_0_759_ri_w2_0 ++
      lg00AdvLow_0_759_ri_w2_1 ++ lg00AdvLow_0_759_ri_w2_2 ++ lg00AdvLow_0_759_ri_w2_3 ++
      lg00AdvLow_0_759_ri_w2_4 ++ lg00AdvLow_0_759_ri_w2_5 ++ lg00AdvLow_0_759_ri_w2_6)]

noncomputable def lg00AdvLow_0_760_ri : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [93, 1], 244, 32⟩
  lb := ⟨[-23, -24], [47, 49], [93, 1], 244, 32⟩
  target := ⟨[-10, -13], [21, 27], [93, 1], 244, 32⟩
  scale := 205
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_760_ri_w0_0 ++ lg00AdvLow_0_760_ri_w0_1 ++ lg00AdvLow_0_760_ri_w0_2 ++
      lg00AdvLow_0_760_ri_w0_3 ++ lg00AdvLow_0_760_ri_w0_4 ++ lg00AdvLow_0_760_ri_w0_5 ++
      lg00AdvLow_0_760_ri_w0_6), (lg00AdvLow_0_760_ri_w1_0 ++ lg00AdvLow_0_760_ri_w1_1 ++
      lg00AdvLow_0_760_ri_w1_2 ++ lg00AdvLow_0_760_ri_w1_3 ++ lg00AdvLow_0_760_ri_w1_4 ++
      lg00AdvLow_0_760_ri_w1_5 ++ lg00AdvLow_0_760_ri_w1_6), (lg00AdvLow_0_760_ri_w2_0 ++
      lg00AdvLow_0_760_ri_w2_1 ++ lg00AdvLow_0_760_ri_w2_2 ++ lg00AdvLow_0_760_ri_w2_3 ++
      lg00AdvLow_0_760_ri_w2_4 ++ lg00AdvLow_0_760_ri_w2_5 ++ lg00AdvLow_0_760_ri_w2_6)]

noncomputable def lg00AdvLow_0_842_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [89, 1], 250, 32⟩
  lb := ⟨[-17, -22], [35, 45], [89, 1], 250, 32⟩
  target := ⟨[-9, -11], [19, 23], [89, 1], 250, 32⟩
  scale := 206
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_842_rr_w0_0 ++ lg00AdvLow_0_842_rr_w0_1 ++ lg00AdvLow_0_842_rr_w0_2 ++
      lg00AdvLow_0_842_rr_w0_3 ++ lg00AdvLow_0_842_rr_w0_4 ++ lg00AdvLow_0_842_rr_w0_5 ++
      lg00AdvLow_0_842_rr_w0_6), (lg00AdvLow_0_842_rr_w1_0 ++ lg00AdvLow_0_842_rr_w1_1 ++
      lg00AdvLow_0_842_rr_w1_2 ++ lg00AdvLow_0_842_rr_w1_3 ++ lg00AdvLow_0_842_rr_w1_4 ++
      lg00AdvLow_0_842_rr_w1_5 ++ lg00AdvLow_0_842_rr_w1_6), (lg00AdvLow_0_842_rr_w2_0 ++
      lg00AdvLow_0_842_rr_w2_1 ++ lg00AdvLow_0_842_rr_w2_2 ++ lg00AdvLow_0_842_rr_w2_3 ++
      lg00AdvLow_0_842_rr_w2_4 ++ lg00AdvLow_0_842_rr_w2_5 ++ lg00AdvLow_0_842_rr_w2_6)]

noncomputable def lg00AdvLow_0_849_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [63, 1], 240, 32⟩
  lb := ⟨[-7, -9], [15, 19], [63, 1], 240, 32⟩
  target := ⟨[-6, -7], [13, 15], [63, 1], 240, 32⟩
  scale := 207
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_849_rr_w0_0 ++ lg00AdvLow_0_849_rr_w0_1 ++ lg00AdvLow_0_849_rr_w0_2 ++
      lg00AdvLow_0_849_rr_w0_3 ++ lg00AdvLow_0_849_rr_w0_4), (lg00AdvLow_0_849_rr_w1_0 ++
      lg00AdvLow_0_849_rr_w1_1 ++ lg00AdvLow_0_849_rr_w1_2 ++ lg00AdvLow_0_849_rr_w1_3 ++
      lg00AdvLow_0_849_rr_w1_4)]

noncomputable def lg00AdvLow_0_851_rr : PackedAdvice where
  la := ⟨[-17, -22], [35, 45], [89, 1], 244, 32⟩
  lb := ⟨[-17, -22], [35, 45], [89, 1], 244, 32⟩
  target := ⟨[-7, -9], [15, 19], [89, 1], 244, 32⟩
  scale := 207
  outLog := 198
  rounded :=
    [(lg00AdvLow_0_851_rr_w0_0 ++ lg00AdvLow_0_851_rr_w0_1 ++ lg00AdvLow_0_851_rr_w0_2 ++
      lg00AdvLow_0_851_rr_w0_3 ++ lg00AdvLow_0_851_rr_w0_4 ++ lg00AdvLow_0_851_rr_w0_5 ++
      lg00AdvLow_0_851_rr_w0_6), (lg00AdvLow_0_851_rr_w1_0 ++ lg00AdvLow_0_851_rr_w1_1 ++
      lg00AdvLow_0_851_rr_w1_2 ++ lg00AdvLow_0_851_rr_w1_3 ++ lg00AdvLow_0_851_rr_w1_4 ++
      lg00AdvLow_0_851_rr_w1_5 ++ lg00AdvLow_0_851_rr_w1_6), (lg00AdvLow_0_851_rr_w2_0 ++
      lg00AdvLow_0_851_rr_w2_1 ++ lg00AdvLow_0_851_rr_w2_2 ++ lg00AdvLow_0_851_rr_w2_3 ++
      lg00AdvLow_0_851_rr_w2_4 ++ lg00AdvLow_0_851_rr_w2_5 ++ lg00AdvLow_0_851_rr_w2_6)]

noncomputable def lg00AdvLow_1_9_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [112, 1], 269, 32⟩
  lb := ⟨[-22, -32], [49, 62], [112, 1], 269, 32⟩
  target := ⟨[-16, -25], [37, 44], [112, 1], 269, 32⟩
  scale := 204
  outLog := 196
  rounded :=
    [(lg00AdvLow_1_9_0_ir_w0_0 ++ lg00AdvLow_1_9_0_ir_w0_1 ++ lg00AdvLow_1_9_0_ir_w0_2 ++
      lg00AdvLow_1_9_0_ir_w0_3 ++ lg00AdvLow_1_9_0_ir_w0_4 ++ lg00AdvLow_1_9_0_ir_w0_5 ++
      lg00AdvLow_1_9_0_ir_w0_6 ++ lg00AdvLow_1_9_0_ir_w0_7), (lg00AdvLow_1_9_0_ir_w1_0 ++
      lg00AdvLow_1_9_0_ir_w1_1 ++ lg00AdvLow_1_9_0_ir_w1_2 ++ lg00AdvLow_1_9_0_ir_w1_3 ++
      lg00AdvLow_1_9_0_ir_w1_4 ++ lg00AdvLow_1_9_0_ir_w1_5 ++ lg00AdvLow_1_9_0_ir_w1_6 ++
      lg00AdvLow_1_9_0_ir_w1_7), (lg00AdvLow_1_9_0_ir_w2_0 ++ lg00AdvLow_1_9_0_ir_w2_1 ++
      lg00AdvLow_1_9_0_ir_w2_2 ++ lg00AdvLow_1_9_0_ir_w2_3 ++ lg00AdvLow_1_9_0_ir_w2_4 ++
      lg00AdvLow_1_9_0_ir_w2_5 ++ lg00AdvLow_1_9_0_ir_w2_6 ++ lg00AdvLow_1_9_0_ir_w2_7)]

noncomputable def lg00AdvLow_1_9_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [112, 1], 269, 32⟩
  lb := ⟨[-22, -32], [49, 62], [112, 1], 269, 32⟩
  target := ⟨[-16, -25], [37, 45], [112, 1], 269, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_9_1_ir_w0_0 ++ lg00AdvLow_1_9_1_ir_w0_1 ++ lg00AdvLow_1_9_1_ir_w0_2 ++
      lg00AdvLow_1_9_1_ir_w0_3 ++ lg00AdvLow_1_9_1_ir_w0_4 ++ lg00AdvLow_1_9_1_ir_w0_5 ++
      lg00AdvLow_1_9_1_ir_w0_6 ++ lg00AdvLow_1_9_1_ir_w0_7), (lg00AdvLow_1_9_1_ir_w1_0 ++
      lg00AdvLow_1_9_1_ir_w1_1 ++ lg00AdvLow_1_9_1_ir_w1_2 ++ lg00AdvLow_1_9_1_ir_w1_3 ++
      lg00AdvLow_1_9_1_ir_w1_4 ++ lg00AdvLow_1_9_1_ir_w1_5 ++ lg00AdvLow_1_9_1_ir_w1_6 ++
      lg00AdvLow_1_9_1_ir_w1_7), (lg00AdvLow_1_9_1_ir_w2_0 ++ lg00AdvLow_1_9_1_ir_w2_1 ++
      lg00AdvLow_1_9_1_ir_w2_2 ++ lg00AdvLow_1_9_1_ir_w2_3 ++ lg00AdvLow_1_9_1_ir_w2_4 ++
      lg00AdvLow_1_9_1_ir_w2_5 ++ lg00AdvLow_1_9_1_ir_w2_6 ++ lg00AdvLow_1_9_1_ir_w2_7)]

noncomputable def lg00AdvLow_1_13_0_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-20, -21], [38, 47], [113, 1], 269, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_13_0_ir_w0_0 ++ lg00AdvLow_1_13_0_ir_w0_1 ++ lg00AdvLow_1_13_0_ir_w0_2 ++
      lg00AdvLow_1_13_0_ir_w0_3 ++ lg00AdvLow_1_13_0_ir_w0_4 ++ lg00AdvLow_1_13_0_ir_w0_5 ++
      lg00AdvLow_1_13_0_ir_w0_6 ++ lg00AdvLow_1_13_0_ir_w0_7 ++ lg00AdvLow_1_13_0_ir_w0_8),
      (lg00AdvLow_1_13_0_ir_w1_0 ++ lg00AdvLow_1_13_0_ir_w1_1 ++ lg00AdvLow_1_13_0_ir_w1_2 ++
      lg00AdvLow_1_13_0_ir_w1_3 ++ lg00AdvLow_1_13_0_ir_w1_4 ++ lg00AdvLow_1_13_0_ir_w1_5 ++
      lg00AdvLow_1_13_0_ir_w1_6 ++ lg00AdvLow_1_13_0_ir_w1_7 ++ lg00AdvLow_1_13_0_ir_w1_8),
      (lg00AdvLow_1_13_0_ir_w2_0 ++ lg00AdvLow_1_13_0_ir_w2_1 ++ lg00AdvLow_1_13_0_ir_w2_2 ++
      lg00AdvLow_1_13_0_ir_w2_3 ++ lg00AdvLow_1_13_0_ir_w2_4 ++ lg00AdvLow_1_13_0_ir_w2_5 ++
      lg00AdvLow_1_13_0_ir_w2_6 ++ lg00AdvLow_1_13_0_ir_w2_7 ++ lg00AdvLow_1_13_0_ir_w2_8)]

noncomputable def lg00AdvLow_1_13_1_ir : PackedAdvice where
  la := ⟨[-20, -25], [41, 51], [113, 1], 269, 32⟩
  lb := ⟨[-26, -29], [50, 63], [113, 1], 269, 32⟩
  target := ⟨[-20, -22], [38, 49], [113, 1], 269, 32⟩
  scale := 203
  outLog := 197
  rounded :=
    [(lg00AdvLow_1_13_1_ir_w0_0 ++ lg00AdvLow_1_13_1_ir_w0_1 ++ lg00AdvLow_1_13_1_ir_w0_2 ++
      lg00AdvLow_1_13_1_ir_w0_3 ++ lg00AdvLow_1_13_1_ir_w0_4 ++ lg00AdvLow_1_13_1_ir_w0_5 ++
      lg00AdvLow_1_13_1_ir_w0_6 ++ lg00AdvLow_1_13_1_ir_w0_7 ++ lg00AdvLow_1_13_1_ir_w0_8),
      (lg00AdvLow_1_13_1_ir_w1_0 ++ lg00AdvLow_1_13_1_ir_w1_1 ++ lg00AdvLow_1_13_1_ir_w1_2 ++
      lg00AdvLow_1_13_1_ir_w1_3 ++ lg00AdvLow_1_13_1_ir_w1_4 ++ lg00AdvLow_1_13_1_ir_w1_5 ++
      lg00AdvLow_1_13_1_ir_w1_6 ++ lg00AdvLow_1_13_1_ir_w1_7 ++ lg00AdvLow_1_13_1_ir_w1_8),
      (lg00AdvLow_1_13_1_ir_w2_0 ++ lg00AdvLow_1_13_1_ir_w2_1 ++ lg00AdvLow_1_13_1_ir_w2_2 ++
      lg00AdvLow_1_13_1_ir_w2_3 ++ lg00AdvLow_1_13_1_ir_w2_4 ++ lg00AdvLow_1_13_1_ir_w2_5 ++
      lg00AdvLow_1_13_1_ir_w2_6 ++ lg00AdvLow_1_13_1_ir_w2_7 ++ lg00AdvLow_1_13_1_ir_w2_8)]

noncomputable def lg00AdvLow_0_1501_ri : PackedAdvice where
  la := ⟨[-4, -5], [9, 11], [59, 1], 237, 32⟩
  lb := ⟨[-24, -24], [49, 49], [59, 1], 237, 32⟩
  target := ⟨[-8, -10], [17, 19], [59, 1], 237, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_1501_ri_w0_0 ++ lg00AdvLow_0_1501_ri_w0_1 ++ lg00AdvLow_0_1501_ri_w0_2 ++
      lg00AdvLow_0_1501_ri_w0_3 ++ lg00AdvLow_0_1501_ri_w0_4), (lg00AdvLow_0_1501_ri_w1_0 ++
      lg00AdvLow_0_1501_ri_w1_1 ++ lg00AdvLow_0_1501_ri_w1_2 ++ lg00AdvLow_0_1501_ri_w1_3 ++
      lg00AdvLow_0_1501_ri_w1_4)]

noncomputable def lg00AdvLow_0_1502_ri : PackedAdvice where
  la := ⟨[-4, -5], [9, 11], [59, 1], 238, 32⟩
  lb := ⟨[-24, -24], [49, 49], [59, 1], 238, 32⟩
  target := ⟨[-8, -10], [17, 20], [59, 1], 238, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_1502_ri_w0_0 ++ lg00AdvLow_0_1502_ri_w0_1 ++ lg00AdvLow_0_1502_ri_w0_2 ++
      lg00AdvLow_0_1502_ri_w0_3 ++ lg00AdvLow_0_1502_ri_w0_4), (lg00AdvLow_0_1502_ri_w1_0 ++
      lg00AdvLow_0_1502_ri_w1_1 ++ lg00AdvLow_0_1502_ri_w1_2 ++ lg00AdvLow_0_1502_ri_w1_3 ++
      lg00AdvLow_0_1502_ri_w1_4)]

noncomputable def lg00AdvLow_0_1503_rr : PackedAdvice where
  la := ⟨[-7, -9], [15, 19], [67, 1], 241, 32⟩
  lb := ⟨[-24, -24], [49, 49], [67, 1], 241, 32⟩
  target := ⟨[-8, -10], [17, 20], [67, 1], 241, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_1503_rr_w0_0 ++ lg00AdvLow_0_1503_rr_w0_1 ++ lg00AdvLow_0_1503_rr_w0_2 ++
      lg00AdvLow_0_1503_rr_w0_3 ++ lg00AdvLow_0_1503_rr_w0_4), (lg00AdvLow_0_1503_rr_w1_0 ++
      lg00AdvLow_0_1503_rr_w1_1 ++ lg00AdvLow_0_1503_rr_w1_2 ++ lg00AdvLow_0_1503_rr_w1_3 ++
      lg00AdvLow_0_1503_rr_w1_4)]

noncomputable def lg00AdvLow_0_1504_rr : PackedAdvice where
  la := ⟨[-5, -7], [11, 15], [63, 1], 243, 32⟩
  lb := ⟨[-24, -24], [49, 49], [63, 1], 243, 32⟩
  target := ⟨[-8, -12], [18, 25], [63, 1], 243, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_1504_rr_w0_0 ++ lg00AdvLow_0_1504_rr_w0_1 ++ lg00AdvLow_0_1504_rr_w0_2 ++
      lg00AdvLow_0_1504_rr_w0_3 ++ lg00AdvLow_0_1504_rr_w0_4), (lg00AdvLow_0_1504_rr_w1_0 ++
      lg00AdvLow_0_1504_rr_w1_1 ++ lg00AdvLow_0_1504_rr_w1_2 ++ lg00AdvLow_0_1504_rr_w1_3 ++
      lg00AdvLow_0_1504_rr_w1_4)]

noncomputable def lg00AdvLow_0_1505_rr : PackedAdvice where
  la := ⟨[-4, -5], [9, 11], [59, 1], 238, 32⟩
  lb := ⟨[-24, -24], [49, 49], [59, 1], 238, 32⟩
  target := ⟨[-8, -10], [18, 20], [59, 1], 238, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_1505_rr_w0_0 ++ lg00AdvLow_0_1505_rr_w0_1 ++ lg00AdvLow_0_1505_rr_w0_2 ++
      lg00AdvLow_0_1505_rr_w0_3 ++ lg00AdvLow_0_1505_rr_w0_4), (lg00AdvLow_0_1505_rr_w1_0 ++
      lg00AdvLow_0_1505_rr_w1_1 ++ lg00AdvLow_0_1505_rr_w1_2 ++ lg00AdvLow_0_1505_rr_w1_3 ++
      lg00AdvLow_0_1505_rr_w1_4)]

noncomputable def lg00AdvLow_0_1506_rr : PackedAdvice where
  la := ⟨[-4, -5], [9, 11], [59, 1], 238, 32⟩
  lb := ⟨[-24, -24], [49, 49], [59, 1], 238, 32⟩
  target := ⟨[-8, -10], [18, 20], [59, 1], 238, 32⟩
  scale := 206
  outLog := 200
  rounded :=
    [(lg00AdvLow_0_1506_rr_w0_0 ++ lg00AdvLow_0_1506_rr_w0_1 ++ lg00AdvLow_0_1506_rr_w0_2 ++
      lg00AdvLow_0_1506_rr_w0_3 ++ lg00AdvLow_0_1506_rr_w0_4), (lg00AdvLow_0_1506_rr_w1_0 ++
      lg00AdvLow_0_1506_rr_w1_1 ++ lg00AdvLow_0_1506_rr_w1_2 ++ lg00AdvLow_0_1506_rr_w1_3 ++
      lg00AdvLow_0_1506_rr_w1_4)]


end KAM.LG00Cert
