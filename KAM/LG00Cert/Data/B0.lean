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

/-!
# LG00 advice records and books, part 0 (generated)
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- Character witness 0 (key [0, 2]). -/
def lg00CharP0 : CertPoly LGF := ⟨lg00Char0_0⟩

/-- Character witness 1 (key [0, 4]). -/
def lg00CharP1 : CertPoly LGF := ⟨lg00Char1_0⟩

/-- Character witness 2 (key [0, 6]). -/
def lg00CharP2 : CertPoly LGF := ⟨lg00Char2_0⟩

/-- Character witness 3 (key [1, -5]). -/
def lg00CharP3 : CertPoly LGF := ⟨lg00Char3_0⟩

/-- Character witness 4 (key [1, -3]). -/
def lg00CharP4 : CertPoly LGF := ⟨lg00Char4_0⟩

/-- Character witness 5 (key [1, -1]). -/
def lg00CharP5 : CertPoly LGF := ⟨lg00Char5_0⟩

/-- Character witness 6 (key [1, 1]). -/
def lg00CharP6 : CertPoly LGF := ⟨lg00Char6_0⟩

/-- Character witness 7 (key [1, 3]). -/
def lg00CharP7 : CertPoly LGF := ⟨lg00Char7_0⟩

/-- Character witness 8 (key [1, 5]). -/
def lg00CharP8 : CertPoly LGF := ⟨lg00Char8_0⟩

/-- Character witness 9 (key [2, -4]). -/
def lg00CharP9 : CertPoly LGF := ⟨lg00Char9_0⟩

/-- Character witness 10 (key [2, -2]). -/
def lg00CharP10 : CertPoly LGF := ⟨lg00Char10_0⟩

/-- Character witness 11 (key [2, 0]). -/
def lg00CharP11 : CertPoly LGF := ⟨lg00Char11_0⟩

/-- Character witness 12 (key [2, 2]). -/
def lg00CharP12 : CertPoly LGF := ⟨lg00Char12_0⟩

/-- Character witness 13 (key [2, 4]). -/
def lg00CharP13 : CertPoly LGF := ⟨lg00Char13_0⟩

/-- Character witness 14 (key [3, -3]). -/
def lg00CharP14 : CertPoly LGF := ⟨lg00Char14_0⟩

/-- Character witness 15 (key [3, -1]). -/
def lg00CharP15 : CertPoly LGF := ⟨lg00Char15_0⟩

/-- Character witness 16 (key [3, 1]). -/
def lg00CharP16 : CertPoly LGF := ⟨lg00Char16_0⟩

/-- Character witness 17 (key [3, 3]). -/
def lg00CharP17 : CertPoly LGF := ⟨lg00Char17_0⟩

/-- Character witness 18 (key [4, -2]). -/
def lg00CharP18 : CertPoly LGF := ⟨lg00Char18_0⟩

/-- Character witness 19 (key [4, 0]). -/
def lg00CharP19 : CertPoly LGF := ⟨lg00Char19_0⟩

/-- Character witness 20 (key [4, 2]). -/
def lg00CharP20 : CertPoly LGF := ⟨lg00Char20_0⟩

/-- Character witness 21 (key [5, -1]). -/
def lg00CharP21 : CertPoly LGF := ⟨lg00Char21_0⟩

/-- Character witness 22 (key [5, 1]). -/
def lg00CharP22 : CertPoly LGF := ⟨lg00Char22_0⟩

/-- Character witness 23 (key [6, 0]). -/
def lg00CharP23 : CertPoly LGF := ⟨lg00Char23_0⟩

/-- The advice of an empty real part (never read: `packedRealProduct` returns early). -/
def lg00AdvZero : PackedAdvice :=
  ⟨⟨[0, 0], [1, 1], [1, 1], 1, 1⟩, ⟨[0, 0], [1, 1], [1, 1], 1, 1⟩,
    ⟨[0, 0], [1, 1], [1, 1], 1, 1⟩, 1, [], 0⟩

def lg00AdvFull_1_0_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [23, 29], [49, 1], 202, 32⟩
  target := ⟨[-20, -23], [39, 49], [49, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_0_0_ir_w0_0 ++ lg00AdvFull_1_0_0_ir_w0_1 ++ lg00AdvFull_1_0_0_ir_w0_2 ++
      lg00AdvFull_1_0_0_ir_w0_3)]

def lg00AdvFull_1_0_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [23, 29], [49, 1], 202, 32⟩
  target := ⟨[-20, -23], [39, 49], [49, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_0_1_ir_w0_0 ++ lg00AdvFull_1_0_1_ir_w0_1 ++ lg00AdvFull_1_0_1_ir_w0_2 ++
      lg00AdvFull_1_0_1_ir_w0_3)]

def lg00AdvFull_0_45_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 182, 32⟩
  lb := ⟨[-11, -17], [23, 35], [55, 1], 182, 32⟩
  target := ⟨[-8, -10], [17, 21], [55, 1], 182, 32⟩
  scale := 116
  outLog := 86
  rounded :=
    [(lg00AdvFull_0_45_rr_w0_0 ++ lg00AdvFull_0_45_rr_w0_1 ++ lg00AdvFull_0_45_rr_w0_2 ++
      lg00AdvFull_0_45_rr_w0_3)]

def lg00AdvFull_0_46_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [54, 1], 127, 32⟩
  lb := ⟨[-11, -16], [22, 34], [54, 1], 127, 32⟩
  target := ⟨[0, -2], [1, 5], [54, 1], 127, 32⟩
  scale := 122
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_46_ri_w0_0 ++ lg00AdvFull_0_46_ri_w0_1 ++ lg00AdvFull_0_46_ri_w0_2 ++
      lg00AdvFull_0_46_ri_w0_3)]

def lg00AdvFull_0_66_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  target := ⟨[-13, -17], [27, 35], [41, 1], 184, 32⟩
  scale := 114
  outLog := 113
  rounded :=
    [(lg00AdvFull_0_66_rr_w0_0 ++ lg00AdvFull_0_66_rr_w0_1 ++ lg00AdvFull_0_66_rr_w0_2)]

def lg00AdvFull_1_1_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-21, -23], [41, 50], [50, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_1_0_ir_w0_0 ++ lg00AdvFull_1_1_0_ir_w0_1 ++ lg00AdvFull_1_1_0_ir_w0_2 ++
      lg00AdvFull_1_1_0_ir_w0_3)]

def lg00AdvFull_1_1_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-21, -23], [41, 50], [50, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_1_1_ir_w0_0 ++ lg00AdvFull_1_1_1_ir_w0_1 ++ lg00AdvFull_1_1_1_ir_w0_2 ++
      lg00AdvFull_1_1_1_ir_w0_3)]

def lg00AdvFull_0_145_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [75, 1], 178, 32⟩
  lb := ⟨[-12, -20], [25, 41], [75, 1], 178, 32⟩
  target := ⟨[-13, -20], [27, 41], [75, 1], 178, 32⟩
  scale := 114
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_145_rr_w0_0 ++ lg00AdvFull_0_145_rr_w0_1 ++ lg00AdvFull_0_145_rr_w0_2 ++
      lg00AdvFull_0_145_rr_w0_3 ++ lg00AdvFull_0_145_rr_w0_4 ++ lg00AdvFull_0_145_rr_w0_5)]

def lg00AdvFull_0_146_ri : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [75, 1], 172, 32⟩
  lb := ⟨[-12, -20], [25, 41], [75, 1], 172, 32⟩
  target := ⟨[-13, -21], [27, 43], [75, 1], 172, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_146_ri_w0_0 ++ lg00AdvFull_0_146_ri_w0_1 ++ lg00AdvFull_0_146_ri_w0_2 ++
      lg00AdvFull_0_146_ri_w0_3 ++ lg00AdvFull_0_146_ri_w0_4 ++ lg00AdvFull_0_146_ri_w0_5)]

def lg00AdvFull_0_147_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [61, 1], 181, 32⟩
  lb := ⟨[-12, -20], [25, 41], [61, 1], 181, 32⟩
  target := ⟨[-14, -21], [29, 43], [61, 1], 181, 32⟩
  scale := 114
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_147_rr_w0_0 ++ lg00AdvFull_0_147_rr_w0_1 ++ lg00AdvFull_0_147_rr_w0_2 ++
      lg00AdvFull_0_147_rr_w0_3 ++ lg00AdvFull_0_147_rr_w0_4)]

def lg00AdvFull_0_179_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  target := ⟨[-13, -17], [27, 35], [41, 1], 184, 32⟩
  scale := 114
  outLog := 113
  rounded :=
    [(lg00AdvFull_0_179_rr_w0_0 ++ lg00AdvFull_0_179_rr_w0_1 ++ lg00AdvFull_0_179_rr_w0_2)]

def lg00AdvFull_0_186_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [55, 1], 174, 32⟩
  lb := ⟨[-8, -10], [17, 21], [55, 1], 174, 32⟩
  target := ⟨[-12, -16], [25, 33], [55, 1], 174, 32⟩
  scale := 114
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_186_rr_w0_0 ++ lg00AdvFull_0_186_rr_w0_1 ++ lg00AdvFull_0_186_rr_w0_2 ++
      lg00AdvFull_0_186_rr_w0_3)]

def lg00AdvFull_0_187_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 177, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 177, 32⟩
  target := ⟨[-12, -16], [25, 33], [41, 1], 177, 32⟩
  scale := 114
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_187_rr_w0_0 ++ lg00AdvFull_0_187_rr_w0_1 ++ lg00AdvFull_0_187_rr_w0_2)]

def lg00AdvFull_1_2_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-14, -14], [26, 32], [52, 1], 203, 32⟩
  target := ⟨[-22, -24], [42, 52], [52, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_2_0_ir_w0_0 ++ lg00AdvFull_1_2_0_ir_w0_1 ++ lg00AdvFull_1_2_0_ir_w0_2 ++
      lg00AdvFull_1_2_0_ir_w0_3)]

def lg00AdvFull_1_2_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-14, -14], [26, 32], [52, 1], 203, 32⟩
  target := ⟨[-22, -24], [42, 52], [52, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_2_1_ir_w0_0 ++ lg00AdvFull_1_2_1_ir_w0_1 ++ lg00AdvFull_1_2_1_ir_w0_2 ++
      lg00AdvFull_1_2_1_ir_w0_3)]

def lg00AdvFull_0_309_rr : PackedAdvice where
  la := ⟨[-12, -15], [25, 31], [73, 1], 175, 32⟩
  lb := ⟨[-12, -21], [25, 43], [73, 1], 175, 32⟩
  target := ⟨[-14, -21], [29, 43], [73, 1], 175, 32⟩
  scale := 113
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_309_rr_w0_0 ++ lg00AdvFull_0_309_rr_w0_1 ++ lg00AdvFull_0_309_rr_w0_2 ++
      lg00AdvFull_0_309_rr_w0_3 ++ lg00AdvFull_0_309_rr_w0_4 ++ lg00AdvFull_0_309_rr_w0_5)]

def lg00AdvFull_0_310_ri : PackedAdvice where
  la := ⟨[-12, -15], [25, 31], [73, 1], 174, 32⟩
  lb := ⟨[-12, -21], [25, 43], [73, 1], 174, 32⟩
  target := ⟨[-14, -22], [29, 45], [73, 1], 174, 32⟩
  scale := 113
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_310_ri_w0_0 ++ lg00AdvFull_0_310_ri_w0_1 ++ lg00AdvFull_0_310_ri_w0_2 ++
      lg00AdvFull_0_310_ri_w0_3 ++ lg00AdvFull_0_310_ri_w0_4 ++ lg00AdvFull_0_310_ri_w0_5)]

def lg00AdvFull_0_311_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [77, 1], 180, 32⟩
  lb := ⟨[-12, -21], [25, 43], [77, 1], 180, 32⟩
  target := ⟨[-15, -22], [31, 45], [77, 1], 180, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_311_rr_w0_0 ++ lg00AdvFull_0_311_rr_w0_1 ++ lg00AdvFull_0_311_rr_w0_2 ++
      lg00AdvFull_0_311_rr_w0_3 ++ lg00AdvFull_0_311_rr_w0_4 ++ lg00AdvFull_0_311_rr_w0_5)]

def lg00AdvFull_1_11_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [44, 1], 199, 32⟩
  lb := ⟨[-9, -11], [20, 24], [44, 1], 199, 32⟩
  target := ⟨[-17, -21], [36, 44], [44, 1], 199, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_11_0_ir_w0_0 ++ lg00AdvFull_1_11_0_ir_w0_1 ++ lg00AdvFull_1_11_0_ir_w0_2 ++
      lg00AdvFull_1_11_0_ir_w0_3)]

def lg00AdvFull_1_11_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [44, 1], 199, 32⟩
  lb := ⟨[-9, -11], [20, 24], [44, 1], 199, 32⟩
  target := ⟨[-17, -21], [36, 44], [44, 1], 199, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_11_1_ir_w0_0 ++ lg00AdvFull_1_11_1_ir_w0_1 ++ lg00AdvFull_1_11_1_ir_w0_2 ++
      lg00AdvFull_1_11_1_ir_w0_3)]

def lg00AdvFull_0_380_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [43, 1], 181, 32⟩
  lb := ⟨[-12, -11], [25, 23], [43, 1], 181, 32⟩
  target := ⟨[-8, -10], [17, 21], [43, 1], 181, 32⟩
  scale := 116
  outLog := 87
  rounded :=
    [(lg00AdvFull_0_380_rr_w0_0 ++ lg00AdvFull_0_380_rr_w0_1 ++ lg00AdvFull_0_380_rr_w0_2 ++
      lg00AdvFull_0_380_rr_w0_3)]

def lg00AdvFull_0_381_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [44, 1], 129, 32⟩
  lb := ⟨[-10, -12], [23, 24], [44, 1], 129, 32⟩
  target := ⟨[-2, -1], [5, 3], [44, 1], 129, 32⟩
  scale := 121
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_381_ri_w0_0 ++ lg00AdvFull_0_381_ri_w0_1 ++ lg00AdvFull_0_381_ri_w0_2 ++
      lg00AdvFull_0_381_ri_w0_3)]

def lg00AdvFull_0_405_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 185, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 185, 32⟩
  target := ⟨[-13, -16], [27, 33], [41, 1], 185, 32⟩
  scale := 114
  outLog := 112
  rounded :=
    [(lg00AdvFull_0_405_rr_w0_0 ++ lg00AdvFull_0_405_rr_w0_1 ++ lg00AdvFull_0_405_rr_w0_2)]

def lg00AdvFull_1_10_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 202, 32⟩
  lb := ⟨[-9, -14], [21, 27], [47, 1], 202, 32⟩
  target := ⟨[-17, -24], [37, 47], [47, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_10_0_ir_w0_0 ++ lg00AdvFull_1_10_0_ir_w0_1 ++ lg00AdvFull_1_10_0_ir_w0_2 ++
      lg00AdvFull_1_10_0_ir_w0_3)]

def lg00AdvFull_1_10_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 202, 32⟩
  lb := ⟨[-9, -14], [21, 27], [47, 1], 202, 32⟩
  target := ⟨[-17, -24], [37, 47], [47, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_10_1_ir_w0_0 ++ lg00AdvFull_1_10_1_ir_w0_1 ++ lg00AdvFull_1_10_1_ir_w0_2 ++
      lg00AdvFull_1_10_1_ir_w0_3)]

def lg00AdvFull_1_12_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-20, -23], [40, 49], [49, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_12_0_ir_w0_0 ++ lg00AdvFull_1_12_0_ir_w0_1 ++ lg00AdvFull_1_12_0_ir_w0_2 ++
      lg00AdvFull_1_12_0_ir_w0_3)]

def lg00AdvFull_1_12_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-20, -23], [40, 49], [49, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_12_1_ir_w0_0 ++ lg00AdvFull_1_12_1_ir_w0_1 ++ lg00AdvFull_1_12_1_ir_w0_2 ++
      lg00AdvFull_1_12_1_ir_w0_3)]

def lg00AdvFull_0_743_rr : PackedAdvice where
  la := ⟨[-13, -16], [27, 33], [67, 1], 177, 32⟩
  lb := ⟨[-13, -17], [27, 35], [67, 1], 177, 32⟩
  target := ⟨[-15, -20], [31, 41], [67, 1], 177, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_743_rr_w0_0 ++ lg00AdvFull_0_743_rr_w0_1 ++ lg00AdvFull_0_743_rr_w0_2 ++
      lg00AdvFull_0_743_rr_w0_3 ++ lg00AdvFull_0_743_rr_w0_4)]

def lg00AdvFull_0_744_ri : PackedAdvice where
  la := ⟨[-13, -16], [27, 33], [67, 1], 173, 32⟩
  lb := ⟨[-13, -17], [27, 35], [67, 1], 173, 32⟩
  target := ⟨[-16, -19], [33, 39], [67, 1], 173, 32⟩
  scale := 113
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_744_ri_w0_0 ++ lg00AdvFull_0_744_ri_w0_1 ++ lg00AdvFull_0_744_ri_w0_2 ++
      lg00AdvFull_0_744_ri_w0_3 ++ lg00AdvFull_0_744_ri_w0_4)]

def lg00AdvFull_0_745_ri : PackedAdvice where
  la := ⟨[-13, -16], [27, 33], [67, 1], 175, 32⟩
  lb := ⟨[-13, -17], [27, 35], [67, 1], 175, 32⟩
  target := ⟨[-16, -20], [33, 41], [67, 1], 175, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_745_ri_w0_0 ++ lg00AdvFull_0_745_ri_w0_1 ++ lg00AdvFull_0_745_ri_w0_2 ++
      lg00AdvFull_0_745_ri_w0_3 ++ lg00AdvFull_0_745_ri_w0_4)]

def lg00AdvFull_0_746_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 179, 32⟩
  lb := ⟨[-13, -17], [27, 35], [55, 1], 179, 32⟩
  target := ⟨[-15, -20], [31, 41], [55, 1], 179, 32⟩
  scale := 113
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_746_rr_w0_0 ++ lg00AdvFull_0_746_rr_w0_1 ++ lg00AdvFull_0_746_rr_w0_2 ++
      lg00AdvFull_0_746_rr_w0_3)]

def lg00AdvFull_0_747_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 180, 32⟩
  lb := ⟨[-13, -17], [27, 35], [55, 1], 180, 32⟩
  target := ⟨[-15, -19], [31, 39], [55, 1], 180, 32⟩
  scale := 113
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_747_rr_w0_0 ++ lg00AdvFull_0_747_rr_w0_1 ++ lg00AdvFull_0_747_rr_w0_2 ++
      lg00AdvFull_0_747_rr_w0_3)]

def lg00AdvFull_0_842_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  target := ⟨[-13, -17], [27, 35], [41, 1], 184, 32⟩
  scale := 114
  outLog := 113
  rounded :=
    [(lg00AdvFull_0_842_rr_w0_0 ++ lg00AdvFull_0_842_rr_w0_1 ++ lg00AdvFull_0_842_rr_w0_2)]

def lg00AdvFull_0_849_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [55, 1], 175, 32⟩
  lb := ⟨[-13, -17], [27, 35], [55, 1], 175, 32⟩
  target := ⟨[-12, -15], [25, 31], [55, 1], 175, 32⟩
  scale := 114
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_849_rr_w0_0 ++ lg00AdvFull_0_849_rr_w0_1 ++ lg00AdvFull_0_849_rr_w0_2 ++
      lg00AdvFull_0_849_rr_w0_3)]

def lg00AdvFull_0_851_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 178, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 178, 32⟩
  target := ⟨[-12, -15], [25, 31], [41, 1], 178, 32⟩
  scale := 115
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_851_rr_w0_0 ++ lg00AdvFull_0_851_rr_w0_1 ++ lg00AdvFull_0_851_rr_w0_2)]

def lg00AdvFull_1_9_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-10, -16], [24, 30], [50, 1], 203, 32⟩
  target := ⟨[-18, -26], [40, 50], [50, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_9_0_ir_w0_0 ++ lg00AdvFull_1_9_0_ir_w0_1 ++ lg00AdvFull_1_9_0_ir_w0_2 ++
      lg00AdvFull_1_9_0_ir_w0_3)]

def lg00AdvFull_1_9_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-10, -16], [24, 30], [50, 1], 203, 32⟩
  target := ⟨[-18, -26], [40, 50], [50, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_9_1_ir_w0_0 ++ lg00AdvFull_1_9_1_ir_w0_1 ++ lg00AdvFull_1_9_1_ir_w0_2 ++
      lg00AdvFull_1_9_1_ir_w0_3)]

def lg00AdvFull_1_13_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-21, -23], [41, 50], [50, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_13_0_ir_w0_0 ++ lg00AdvFull_1_13_0_ir_w0_1 ++ lg00AdvFull_1_13_0_ir_w0_2 ++
      lg00AdvFull_1_13_0_ir_w0_3)]

def lg00AdvFull_1_13_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-21, -23], [41, 50], [50, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_13_1_ir_w0_0 ++ lg00AdvFull_1_13_1_ir_w0_1 ++ lg00AdvFull_1_13_1_ir_w0_2 ++
      lg00AdvFull_1_13_1_ir_w0_3)]

def lg00AdvFull_0_1500_rr : PackedAdvice where
  la := ⟨[-12, -15], [25, 31], [71, 1], 175, 32⟩
  lb := ⟨[-13, -20], [27, 41], [71, 1], 175, 32⟩
  target := ⟨[-15, -21], [31, 43], [71, 1], 175, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_1500_rr_w0_0 ++ lg00AdvFull_0_1500_rr_w0_1 ++ lg00AdvFull_0_1500_rr_w0_2 ++
      lg00AdvFull_0_1500_rr_w0_3 ++ lg00AdvFull_0_1500_rr_w0_4 ++ lg00AdvFull_0_1500_rr_w0_5)]

def lg00AdvFull_0_1501_ri : PackedAdvice where
  la := ⟨[-12, -15], [25, 31], [71, 1], 173, 32⟩
  lb := ⟨[-13, -20], [27, 41], [71, 1], 173, 32⟩
  target := ⟨[-16, -20], [33, 41], [71, 1], 173, 32⟩
  scale := 113
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_1501_ri_w0_0 ++ lg00AdvFull_0_1501_ri_w0_1 ++ lg00AdvFull_0_1501_ri_w0_2 ++
      lg00AdvFull_0_1501_ri_w0_3 ++ lg00AdvFull_0_1501_ri_w0_4 ++ lg00AdvFull_0_1501_ri_w0_5)]

def lg00AdvFull_0_1502_ri : PackedAdvice where
  la := ⟨[-12, -15], [25, 31], [71, 1], 175, 32⟩
  lb := ⟨[-13, -20], [27, 41], [71, 1], 175, 32⟩
  target := ⟨[-16, -21], [33, 43], [71, 1], 175, 32⟩
  scale := 113
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_1502_ri_w0_0 ++ lg00AdvFull_0_1502_ri_w0_1 ++ lg00AdvFull_0_1502_ri_w0_2 ++
      lg00AdvFull_0_1502_ri_w0_3 ++ lg00AdvFull_0_1502_ri_w0_4 ++ lg00AdvFull_0_1502_ri_w0_5)]

def lg00AdvFull_0_1503_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [75, 1], 177, 32⟩
  lb := ⟨[-13, -20], [27, 41], [75, 1], 177, 32⟩
  target := ⟨[-16, -21], [33, 43], [75, 1], 177, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_1503_rr_w0_0 ++ lg00AdvFull_0_1503_rr_w0_1 ++ lg00AdvFull_0_1503_rr_w0_2 ++
      lg00AdvFull_0_1503_rr_w0_3 ++ lg00AdvFull_0_1503_rr_w0_4 ++ lg00AdvFull_0_1503_rr_w0_5)]

def lg00AdvFull_0_1504_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [69, 1], 179, 32⟩
  lb := ⟨[-13, -20], [27, 41], [69, 1], 179, 32⟩
  target := ⟨[-16, -22], [33, 45], [69, 1], 179, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_1504_rr_w0_0 ++ lg00AdvFull_0_1504_rr_w0_1 ++ lg00AdvFull_0_1504_rr_w0_2 ++
      lg00AdvFull_0_1504_rr_w0_3 ++ lg00AdvFull_0_1504_rr_w0_4)]

def lg00AdvFull_0_1650_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 186, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 186, 32⟩
  target := ⟨[-13, -15], [27, 31], [41, 1], 186, 32⟩
  scale := 114
  outLog := 113
  rounded :=
    [(lg00AdvFull_0_1650_rr_w0_0 ++ lg00AdvFull_0_1650_rr_w0_1 ++ lg00AdvFull_0_1650_rr_w0_2)]

def lg00AdvFull_1_19_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [44, 1], 200, 32⟩
  lb := ⟨[-10, -11], [21, 24], [44, 1], 200, 32⟩
  target := ⟨[-18, -21], [37, 44], [44, 1], 200, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_19_0_ir_w0_0 ++ lg00AdvFull_1_19_0_ir_w0_1 ++ lg00AdvFull_1_19_0_ir_w0_2 ++
      lg00AdvFull_1_19_0_ir_w0_3)]

def lg00AdvFull_1_19_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [44, 1], 200, 32⟩
  lb := ⟨[-10, -11], [21, 24], [44, 1], 200, 32⟩
  target := ⟨[-18, -21], [37, 44], [44, 1], 200, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_19_1_ir_w0_0 ++ lg00AdvFull_1_19_1_ir_w0_1 ++ lg00AdvFull_1_19_1_ir_w0_2 ++
      lg00AdvFull_1_19_1_ir_w0_3)]

def lg00AdvFull_0_1729_rr : PackedAdvice where
  la := ⟨[-13, -15], [27, 31], [55, 1], 175, 32⟩
  lb := ⟨[-14, -12], [29, 25], [55, 1], 175, 32⟩
  target := ⟨[-15, -14], [31, 29], [55, 1], 175, 32⟩
  scale := 114
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_1729_rr_w0_0 ++ lg00AdvFull_0_1729_rr_w0_1 ++ lg00AdvFull_0_1729_rr_w0_2 ++
      lg00AdvFull_0_1729_rr_w0_3)]

def lg00AdvFull_0_1730_ri : PackedAdvice where
  la := ⟨[-13, -15], [27, 31], [55, 1], 174, 32⟩
  lb := ⟨[-14, -12], [29, 25], [55, 1], 174, 32⟩
  target := ⟨[-15, -14], [31, 29], [55, 1], 174, 32⟩
  scale := 114
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_1730_ri_w0_0 ++ lg00AdvFull_0_1730_ri_w0_1 ++ lg00AdvFull_0_1730_ri_w0_2 ++
      lg00AdvFull_0_1730_ri_w0_3)]

def lg00AdvFull_0_1731_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [45, 1], 178, 32⟩
  lb := ⟨[-14, -12], [29, 25], [45, 1], 178, 32⟩
  target := ⟨[-15, -14], [31, 29], [45, 1], 178, 32⟩
  scale := 114
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_1731_rr_w0_0 ++ lg00AdvFull_0_1731_rr_w0_1 ++ lg00AdvFull_0_1731_rr_w0_2 ++
      lg00AdvFull_0_1731_rr_w0_3)]

def lg00AdvFull_0_1763_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 186, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 186, 32⟩
  target := ⟨[-13, -15], [27, 31], [41, 1], 186, 32⟩
  scale := 114
  outLog := 113
  rounded :=
    [(lg00AdvFull_0_1763_rr_w0_0 ++ lg00AdvFull_0_1763_rr_w0_1 ++ lg00AdvFull_0_1763_rr_w0_2)]

def lg00AdvFull_0_1777_rr : PackedAdvice where
  la := ⟨[-13, -15], [27, 31], [51, 1], 175, 32⟩
  lb := ⟨[-8, -10], [17, 21], [51, 1], 175, 32⟩
  target := ⟨[-12, -14], [25, 29], [51, 1], 175, 32⟩
  scale := 114
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_1777_rr_w0_0 ++ lg00AdvFull_0_1777_rr_w0_1 ++ lg00AdvFull_0_1777_rr_w0_2 ++
      lg00AdvFull_0_1777_rr_w0_3)]

def lg00AdvFull_0_1778_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 178, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 178, 32⟩
  target := ⟨[-12, -15], [25, 31], [41, 1], 178, 32⟩
  scale := 115
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_1778_rr_w0_0 ++ lg00AdvFull_0_1778_rr_w0_1 ++ lg00AdvFull_0_1778_rr_w0_2)]

def lg00AdvFull_1_18_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [48, 1], 201, 32⟩
  lb := ⟨[-11, -14], [23, 28], [48, 1], 201, 32⟩
  target := ⟨[-19, -24], [39, 48], [48, 1], 201, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_18_0_ir_w0_0 ++ lg00AdvFull_1_18_0_ir_w0_1 ++ lg00AdvFull_1_18_0_ir_w0_2 ++
      lg00AdvFull_1_18_0_ir_w0_3)]

def lg00AdvFull_1_18_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [48, 1], 201, 32⟩
  lb := ⟨[-11, -14], [23, 28], [48, 1], 201, 32⟩
  target := ⟨[-19, -24], [39, 48], [48, 1], 201, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_18_1_ir_w0_0 ++ lg00AdvFull_1_18_1_ir_w0_1 ++ lg00AdvFull_1_18_1_ir_w0_2 ++
      lg00AdvFull_1_18_1_ir_w0_3)]

def lg00AdvFull_1_20_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-20, -23], [40, 49], [49, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_20_0_ir_w0_0 ++ lg00AdvFull_1_20_0_ir_w0_1 ++ lg00AdvFull_1_20_0_ir_w0_2 ++
      lg00AdvFull_1_20_0_ir_w0_3)]

def lg00AdvFull_1_20_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-20, -23], [40, 49], [49, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_20_1_ir_w0_0 ++ lg00AdvFull_1_20_1_ir_w0_1 ++ lg00AdvFull_1_20_1_ir_w0_2 ++
      lg00AdvFull_1_20_1_ir_w0_3)]

def lg00AdvFull_0_2428_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [63, 1], 173, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 173, 32⟩
  target := ⟨[-14, -19], [29, 39], [63, 1], 173, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_2428_rr_w0_0 ++ lg00AdvFull_0_2428_rr_w0_1 ++ lg00AdvFull_0_2428_rr_w0_2 ++
      lg00AdvFull_0_2428_rr_w0_3 ++ lg00AdvFull_0_2428_rr_w0_4)]

def lg00AdvFull_0_2429_ri : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [63, 1], 171, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 171, 32⟩
  target := ⟨[-15, -18], [31, 37], [63, 1], 171, 32⟩
  scale := 114
  outLog := 108
  rounded :=
    [(lg00AdvFull_0_2429_ri_w0_0 ++ lg00AdvFull_0_2429_ri_w0_1 ++ lg00AdvFull_0_2429_ri_w0_2 ++
      lg00AdvFull_0_2429_ri_w0_3 ++ lg00AdvFull_0_2429_ri_w0_4)]

def lg00AdvFull_0_2430_ri : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [63, 1], 172, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 172, 32⟩
  target := ⟨[-15, -20], [31, 41], [63, 1], 172, 32⟩
  scale := 114
  outLog := 108
  rounded :=
    [(lg00AdvFull_0_2430_ri_w0_0 ++ lg00AdvFull_0_2430_ri_w0_1 ++ lg00AdvFull_0_2430_ri_w0_2 ++
      lg00AdvFull_0_2430_ri_w0_3 ++ lg00AdvFull_0_2430_ri_w0_4)]

def lg00AdvFull_0_2431_rr : PackedAdvice where
  la := ⟨[-12, -14], [25, 29], [63, 1], 176, 32⟩
  lb := ⟨[-15, -17], [31, 35], [63, 1], 176, 32⟩
  target := ⟨[-15, -20], [31, 41], [63, 1], 176, 32⟩
  scale := 113
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_2431_rr_w0_0 ++ lg00AdvFull_0_2431_rr_w0_1 ++ lg00AdvFull_0_2431_rr_w0_2 ++
      lg00AdvFull_0_2431_rr_w0_3 ++ lg00AdvFull_0_2431_rr_w0_4)]

def lg00AdvFull_0_2432_rr : PackedAdvice where
  la := ⟨[-13, -15], [27, 31], [65, 1], 176, 32⟩
  lb := ⟨[-15, -17], [31, 35], [65, 1], 176, 32⟩
  target := ⟨[-15, -19], [31, 39], [65, 1], 176, 32⟩
  scale := 114
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_2432_rr_w0_0 ++ lg00AdvFull_0_2432_rr_w0_1 ++ lg00AdvFull_0_2432_rr_w0_2 ++
      lg00AdvFull_0_2432_rr_w0_3 ++ lg00AdvFull_0_2432_rr_w0_4)]

def lg00AdvFull_0_2578_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 186, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 186, 32⟩
  target := ⟨[-13, -15], [27, 31], [41, 1], 186, 32⟩
  scale := 114
  outLog := 113
  rounded :=
    [(lg00AdvFull_0_2578_rr_w0_0 ++ lg00AdvFull_0_2578_rr_w0_1 ++ lg00AdvFull_0_2578_rr_w0_2)]

def lg00AdvFull_0_2585_rr : PackedAdvice where
  la := ⟨[-13, -15], [27, 31], [51, 1], 176, 32⟩
  lb := ⟨[-8, -10], [17, 21], [51, 1], 176, 32⟩
  target := ⟨[-12, -14], [25, 29], [51, 1], 176, 32⟩
  scale := 114
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_2585_rr_w0_0 ++ lg00AdvFull_0_2585_rr_w0_1 ++ lg00AdvFull_0_2585_rr_w0_2 ++
      lg00AdvFull_0_2585_rr_w0_3)]

def lg00AdvFull_0_2586_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 179, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 179, 32⟩
  target := ⟨[-12, -13], [25, 27], [41, 1], 179, 32⟩
  scale := 114
  outLog := 112
  rounded :=
    [(lg00AdvFull_0_2586_rr_w0_0 ++ lg00AdvFull_0_2586_rr_w0_1 ++ lg00AdvFull_0_2586_rr_w0_2)]

def lg00AdvFull_1_23_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [45, 1], 200, 32⟩
  lb := ⟨[-10, -11], [22, 25], [45, 1], 200, 32⟩
  target := ⟨[-18, -21], [38, 45], [45, 1], 200, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_23_0_ir_w0_0 ++ lg00AdvFull_1_23_0_ir_w0_1 ++ lg00AdvFull_1_23_0_ir_w0_2 ++
      lg00AdvFull_1_23_0_ir_w0_3)]

def lg00AdvFull_1_23_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [45, 1], 200, 32⟩
  lb := ⟨[-10, -11], [22, 25], [45, 1], 200, 32⟩
  target := ⟨[-18, -21], [38, 45], [45, 1], 200, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_23_1_ir_w0_0 ++ lg00AdvFull_1_23_1_ir_w0_1 ++ lg00AdvFull_1_23_1_ir_w0_2 ++
      lg00AdvFull_1_23_1_ir_w0_3)]

def lg00AdvFull_0_2708_rr : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [53, 1], 170, 32⟩
  lb := ⟨[-17, -13], [35, 27], [53, 1], 170, 32⟩
  target := ⟨[-13, -13], [27, 27], [53, 1], 170, 32⟩
  scale := 115
  outLog := 108
  rounded :=
    [(lg00AdvFull_0_2708_rr_w0_0 ++ lg00AdvFull_0_2708_rr_w0_1 ++ lg00AdvFull_0_2708_rr_w0_2 ++
      lg00AdvFull_0_2708_rr_w0_3), (lg00AdvFull_0_2708_rr_w1_0 ++ lg00AdvFull_0_2708_rr_w1_1 ++
      lg00AdvFull_0_2708_rr_w1_2 ++ lg00AdvFull_0_2708_rr_w1_3)]

def lg00AdvFull_0_2709_ri : PackedAdvice where
  la := ⟨[-12, -13], [25, 27], [53, 1], 168, 32⟩
  lb := ⟨[-17, -13], [35, 27], [53, 1], 168, 32⟩
  target := ⟨[-13, -13], [27, 27], [53, 1], 168, 32⟩
  scale := 115
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_2709_ri_w0_0 ++ lg00AdvFull_0_2709_ri_w0_1 ++ lg00AdvFull_0_2709_ri_w0_2 ++
      lg00AdvFull_0_2709_ri_w0_3), (lg00AdvFull_0_2709_ri_w1_0 ++ lg00AdvFull_0_2709_ri_w1_1 ++
      lg00AdvFull_0_2709_ri_w1_2 ++ lg00AdvFull_0_2709_ri_w1_3)]

def lg00AdvFull_0_2710_rr : PackedAdvice where
  la := ⟨[-13, -15], [27, 31], [57, 1], 173, 32⟩
  lb := ⟨[-17, -13], [35, 27], [57, 1], 173, 32⟩
  target := ⟨[-14, -14], [29, 29], [57, 1], 173, 32⟩
  scale := 114
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_2710_rr_w0_0 ++ lg00AdvFull_0_2710_rr_w0_1 ++ lg00AdvFull_0_2710_rr_w0_2 ++
      lg00AdvFull_0_2710_rr_w0_3 ++ lg00AdvFull_0_2710_rr_w0_4), (lg00AdvFull_0_2710_rr_w1_0 ++
      lg00AdvFull_0_2710_rr_w1_1 ++ lg00AdvFull_0_2710_rr_w1_2 ++ lg00AdvFull_0_2710_rr_w1_3 ++
      lg00AdvFull_0_2710_rr_w1_4)]

def lg00AdvFull_3_2745_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [41, 1], 205, 32⟩
  lb := ⟨[-9, -10], [19, 21], [41, 1], 205, 32⟩
  target := ⟨[-17, -19], [35, 39], [41, 1], 205, 32⟩
  scale := 113
  outLog := 113
  rounded :=
    [(lg00AdvFull_3_2745_rr_w0_0 ++ lg00AdvFull_3_2745_rr_w0_1 ++ lg00AdvFull_3_2745_rr_w0_2)]

def lg00AdvFull_2_0_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [41, 1], 205, 32⟩
  lb := ⟨[-9, -10], [19, 21], [41, 1], 205, 32⟩
  target := ⟨[-17, -19], [35, 39], [41, 1], 205, 32⟩
  scale := 113
  outLog := 114
  rounded :=
    [(lg00AdvFull_2_0_rr_w0_0 ++ lg00AdvFull_2_0_rr_w0_1 ++ lg00AdvFull_2_0_rr_w0_2)]

def lg00AdvFull_3_2772_rr : PackedAdvice where
  la := ⟨[-10, -13], [21, 27], [53, 1], 205, 32⟩
  lb := ⟨[-10, -13], [21, 27], [53, 1], 205, 32⟩
  target := ⟨[-19, -25], [39, 51], [53, 1], 205, 32⟩
  scale := 112
  outLog := 114
  rounded :=
    [(lg00AdvFull_3_2772_rr_w0_0 ++ lg00AdvFull_3_2772_rr_w0_1 ++ lg00AdvFull_3_2772_rr_w0_2 ++
      lg00AdvFull_3_2772_rr_w0_3)]

def lg00AdvFull_2_1_rr : PackedAdvice where
  la := ⟨[-11, -14], [23, 29], [55, 1], 205, 32⟩
  lb := ⟨[-10, -13], [21, 27], [55, 1], 205, 32⟩
  target := ⟨[-20, -26], [41, 53], [55, 1], 205, 32⟩
  scale := 112
  outLog := 113
  rounded :=
    [(lg00AdvFull_2_1_rr_w0_0 ++ lg00AdvFull_2_1_rr_w0_1 ++ lg00AdvFull_2_1_rr_w0_2 ++
      lg00AdvFull_2_1_rr_w0_3)]

def lg00AdvFull_0_2792_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [47, 1], 205, 32⟩
  lb := ⟨[-10, -13], [21, 27], [47, 1], 205, 32⟩
  target := ⟨[-18, -22], [37, 45], [47, 1], 205, 32⟩
  scale := 113
  outLog := 113
  rounded :=
    [(lg00AdvFull_0_2792_rr_w0_0 ++ lg00AdvFull_0_2792_rr_w0_1 ++ lg00AdvFull_0_2792_rr_w0_2 ++
      lg00AdvFull_0_2792_rr_w0_3)]

def lg00AdvFull_0_2793_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [47, 1], 206, 32⟩
  lb := ⟨[-10, -13], [21, 27], [47, 1], 206, 32⟩
  target := ⟨[-19, -22], [39, 45], [47, 1], 206, 32⟩
  scale := 113
  outLog := 112
  rounded :=
    [(lg00AdvFull_0_2793_rr_w0_0 ++ lg00AdvFull_0_2793_rr_w0_1 ++ lg00AdvFull_0_2793_rr_w0_2 ++
      lg00AdvFull_0_2793_rr_w0_3)]

def lg00AdvFull_0_2794_rr : PackedAdvice where
  la := ⟨[-9, -10], [19, 21], [49, 1], 207, 32⟩
  lb := ⟨[-11, -14], [23, 29], [49, 1], 207, 32⟩
  target := ⟨[-20, -24], [41, 49], [49, 1], 207, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_0_2794_rr_w0_0 ++ lg00AdvFull_0_2794_rr_w0_1 ++ lg00AdvFull_0_2794_rr_w0_2 ++
      lg00AdvFull_0_2794_rr_w0_3)]

def lg00AdvFull_1_5_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [46, 1], 200, 32⟩
  lb := ⟨[-10, -13], [22, 26], [46, 1], 200, 32⟩
  target := ⟨[-18, -23], [38, 46], [46, 1], 200, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_5_0_ir_w0_0 ++ lg00AdvFull_1_5_0_ir_w0_1 ++ lg00AdvFull_1_5_0_ir_w0_2 ++
      lg00AdvFull_1_5_0_ir_w0_3)]

def lg00AdvFull_1_5_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [46, 1], 200, 32⟩
  lb := ⟨[-10, -13], [22, 26], [46, 1], 200, 32⟩
  target := ⟨[-18, -23], [38, 46], [46, 1], 200, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_5_1_ir_w0_0 ++ lg00AdvFull_1_5_1_ir_w0_1 ++ lg00AdvFull_1_5_1_ir_w0_2 ++
      lg00AdvFull_1_5_1_ir_w0_3)]

def lg00AdvFull_1_6_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 201, 32⟩
  lb := ⟨[-11, -12], [22, 27], [47, 1], 201, 32⟩
  target := ⟨[-19, -22], [38, 47], [47, 1], 201, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_6_0_ir_w0_0 ++ lg00AdvFull_1_6_0_ir_w0_1 ++ lg00AdvFull_1_6_0_ir_w0_2 ++
      lg00AdvFull_1_6_0_ir_w0_3)]

def lg00AdvFull_1_6_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 201, 32⟩
  lb := ⟨[-11, -12], [22, 27], [47, 1], 201, 32⟩
  target := ⟨[-19, -22], [38, 47], [47, 1], 201, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_6_1_ir_w0_0 ++ lg00AdvFull_1_6_1_ir_w0_1 ++ lg00AdvFull_1_6_1_ir_w0_2 ++
      lg00AdvFull_1_6_1_ir_w0_3)]

def lg00AdvFull_1_4_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-10, -15], [23, 29], [49, 1], 202, 32⟩
  target := ⟨[-18, -25], [39, 49], [49, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_4_0_ir_w0_0 ++ lg00AdvFull_1_4_0_ir_w0_1 ++ lg00AdvFull_1_4_0_ir_w0_2 ++
      lg00AdvFull_1_4_0_ir_w0_3)]

def lg00AdvFull_1_4_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-10, -15], [23, 29], [49, 1], 202, 32⟩
  target := ⟨[-18, -25], [39, 49], [49, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_4_1_ir_w0_0 ++ lg00AdvFull_1_4_1_ir_w0_1 ++ lg00AdvFull_1_4_1_ir_w0_2 ++
      lg00AdvFull_1_4_1_ir_w0_3)]

def lg00AdvFull_1_7_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 30], [50, 1], 202, 32⟩
  target := ⟨[-20, -23], [40, 50], [50, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_7_0_ir_w0_0 ++ lg00AdvFull_1_7_0_ir_w0_1 ++ lg00AdvFull_1_7_0_ir_w0_2 ++
      lg00AdvFull_1_7_0_ir_w0_3)]

def lg00AdvFull_1_7_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 202, 32⟩
  lb := ⟨[-12, -13], [24, 30], [50, 1], 202, 32⟩
  target := ⟨[-20, -23], [40, 50], [50, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_7_1_ir_w0_0 ++ lg00AdvFull_1_7_1_ir_w0_1 ++ lg00AdvFull_1_7_1_ir_w0_2 ++
      lg00AdvFull_1_7_1_ir_w0_3)]

def lg00AdvFull_0_3617_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [59, 1], 185, 32⟩
  lb := ⟨[-12, -19], [25, 39], [59, 1], 185, 32⟩
  target := ⟨[-17, -23], [35, 47], [59, 1], 185, 32⟩
  scale := 113
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_3617_rr_w0_0 ++ lg00AdvFull_0_3617_rr_w0_1 ++ lg00AdvFull_0_3617_rr_w0_2 ++
      lg00AdvFull_0_3617_rr_w0_3 ++ lg00AdvFull_0_3617_rr_w0_4)]

def lg00AdvFull_0_3618_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [59, 1], 185, 32⟩
  lb := ⟨[-12, -19], [25, 39], [59, 1], 185, 32⟩
  target := ⟨[-17, -23], [35, 47], [59, 1], 185, 32⟩
  scale := 113
  outLog := 111
  rounded :=
    [(lg00AdvFull_0_3618_ri_w0_0 ++ lg00AdvFull_0_3618_ri_w0_1 ++ lg00AdvFull_0_3618_ri_w0_2 ++
      lg00AdvFull_0_3618_ri_w0_3 ++ lg00AdvFull_0_3618_ri_w0_4)]

def lg00AdvFull_0_3619_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [59, 1], 185, 32⟩
  lb := ⟨[-12, -19], [25, 39], [59, 1], 185, 32⟩
  target := ⟨[-17, -24], [35, 49], [59, 1], 185, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_3619_ri_w0_0 ++ lg00AdvFull_0_3619_ri_w0_1 ++ lg00AdvFull_0_3619_ri_w0_2 ++
      lg00AdvFull_0_3619_ri_w0_3 ++ lg00AdvFull_0_3619_ri_w0_4)]

def lg00AdvFull_0_3674_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 184, 32⟩
  target := ⟨[-13, -17], [27, 35], [41, 1], 184, 32⟩
  scale := 114
  outLog := 113
  rounded :=
    [(lg00AdvFull_0_3674_rr_w0_0 ++ lg00AdvFull_0_3674_rr_w0_1 ++ lg00AdvFull_0_3674_rr_w0_2)]

def lg00AdvFull_1_3_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-11, -17], [25, 32], [52, 1], 203, 32⟩
  target := ⟨[-19, -27], [41, 52], [52, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_3_0_ir_w0_0 ++ lg00AdvFull_1_3_0_ir_w0_1 ++ lg00AdvFull_1_3_0_ir_w0_2 ++
      lg00AdvFull_1_3_0_ir_w0_3)]

def lg00AdvFull_1_3_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-11, -17], [25, 32], [52, 1], 203, 32⟩
  target := ⟨[-19, -27], [41, 52], [52, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_3_1_ir_w0_0 ++ lg00AdvFull_1_3_1_ir_w0_1 ++ lg00AdvFull_1_3_1_ir_w0_2 ++
      lg00AdvFull_1_3_1_ir_w0_3)]

def lg00AdvFull_1_8_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-14, -14], [26, 32], [52, 1], 203, 32⟩
  target := ⟨[-22, -24], [42, 52], [52, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_8_0_ir_w0_0 ++ lg00AdvFull_1_8_0_ir_w0_1 ++ lg00AdvFull_1_8_0_ir_w0_2 ++
      lg00AdvFull_1_8_0_ir_w0_3)]

def lg00AdvFull_1_8_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [52, 1], 203, 32⟩
  lb := ⟨[-14, -14], [26, 32], [52, 1], 203, 32⟩
  target := ⟨[-22, -24], [42, 52], [52, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_8_1_ir_w0_0 ++ lg00AdvFull_1_8_1_ir_w0_1 ++ lg00AdvFull_1_8_1_ir_w0_2 ++
      lg00AdvFull_1_8_1_ir_w0_3)]

def lg00AdvFull_0_4482_rr : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [77, 1], 185, 32⟩
  lb := ⟨[-12, -21], [25, 43], [77, 1], 185, 32⟩
  target := ⟨[-17, -24], [35, 49], [77, 1], 185, 32⟩
  scale := 112
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_4482_rr_w0_0 ++ lg00AdvFull_0_4482_rr_w0_1 ++ lg00AdvFull_0_4482_rr_w0_2 ++
      lg00AdvFull_0_4482_rr_w0_3 ++ lg00AdvFull_0_4482_rr_w0_4 ++ lg00AdvFull_0_4482_rr_w0_5)]

def lg00AdvFull_0_4483_ri : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [77, 1], 185, 32⟩
  lb := ⟨[-12, -21], [25, 43], [77, 1], 185, 32⟩
  target := ⟨[-17, -24], [35, 49], [77, 1], 185, 32⟩
  scale := 112
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_4483_ri_w0_0 ++ lg00AdvFull_0_4483_ri_w0_1 ++ lg00AdvFull_0_4483_ri_w0_2 ++
      lg00AdvFull_0_4483_ri_w0_3 ++ lg00AdvFull_0_4483_ri_w0_4 ++ lg00AdvFull_0_4483_ri_w0_5)]

def lg00AdvFull_0_4484_ri : PackedAdvice where
  la := ⟨[-13, -17], [27, 35], [77, 1], 185, 32⟩
  lb := ⟨[-12, -21], [25, 43], [77, 1], 185, 32⟩
  target := ⟨[-18, -25], [37, 51], [77, 1], 185, 32⟩
  scale := 112
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_4484_ri_w0_0 ++ lg00AdvFull_0_4484_ri_w0_1 ++ lg00AdvFull_0_4484_ri_w0_2 ++
      lg00AdvFull_0_4484_ri_w0_3 ++ lg00AdvFull_0_4484_ri_w0_4 ++ lg00AdvFull_0_4484_ri_w0_5)]

def lg00AdvFull_0_4485_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [63, 1], 189, 32⟩
  lb := ⟨[-12, -21], [25, 43], [63, 1], 189, 32⟩
  target := ⟨[-17, -25], [35, 51], [63, 1], 189, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_4485_rr_w0_0 ++ lg00AdvFull_0_4485_rr_w0_1 ++ lg00AdvFull_0_4485_rr_w0_2 ++
      lg00AdvFull_0_4485_rr_w0_3 ++ lg00AdvFull_0_4485_rr_w0_4)]

def lg00AdvFull_1_15_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [46, 1], 200, 32⟩
  lb := ⟨[-10, -13], [21, 26], [46, 1], 200, 32⟩
  target := ⟨[-18, -23], [37, 46], [46, 1], 200, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_15_0_ir_w0_0 ++ lg00AdvFull_1_15_0_ir_w0_1 ++ lg00AdvFull_1_15_0_ir_w0_2 ++
      lg00AdvFull_1_15_0_ir_w0_3)]

def lg00AdvFull_1_15_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [46, 1], 200, 32⟩
  lb := ⟨[-10, -13], [21, 26], [46, 1], 200, 32⟩
  target := ⟨[-18, -23], [37, 46], [46, 1], 200, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_15_1_ir_w0_0 ++ lg00AdvFull_1_15_1_ir_w0_1 ++ lg00AdvFull_1_15_1_ir_w0_2 ++
      lg00AdvFull_1_15_1_ir_w0_3)]

def lg00AdvFull_1_16_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 201, 32⟩
  lb := ⟨[-11, -12], [22, 27], [47, 1], 201, 32⟩
  target := ⟨[-19, -22], [38, 47], [47, 1], 201, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_16_0_ir_w0_0 ++ lg00AdvFull_1_16_0_ir_w0_1 ++ lg00AdvFull_1_16_0_ir_w0_2 ++
      lg00AdvFull_1_16_0_ir_w0_3)]

def lg00AdvFull_1_16_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [47, 1], 201, 32⟩
  lb := ⟨[-11, -12], [22, 27], [47, 1], 201, 32⟩
  target := ⟨[-19, -22], [38, 47], [47, 1], 201, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_16_1_ir_w0_0 ++ lg00AdvFull_1_16_1_ir_w0_1 ++ lg00AdvFull_1_16_1_ir_w0_2 ++
      lg00AdvFull_1_16_1_ir_w0_3)]

def lg00AdvFull_0_5089_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [51, 1], 184, 32⟩
  lb := ⟨[-13, -15], [27, 31], [51, 1], 184, 32⟩
  target := ⟨[-16, -19], [33, 39], [51, 1], 184, 32⟩
  scale := 114
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_5089_rr_w0_0 ++ lg00AdvFull_0_5089_rr_w0_1 ++ lg00AdvFull_0_5089_rr_w0_2 ++
      lg00AdvFull_0_5089_rr_w0_3)]

def lg00AdvFull_0_5090_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [51, 1], 184, 32⟩
  lb := ⟨[-13, -15], [27, 31], [51, 1], 184, 32⟩
  target := ⟨[-16, -19], [33, 39], [51, 1], 184, 32⟩
  scale := 113
  outLog := 112
  rounded :=
    [(lg00AdvFull_0_5090_ri_w0_0 ++ lg00AdvFull_0_5090_ri_w0_1 ++ lg00AdvFull_0_5090_ri_w0_2 ++
      lg00AdvFull_0_5090_ri_w0_3)]

def lg00AdvFull_0_5091_ri : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [51, 1], 184, 32⟩
  lb := ⟨[-13, -15], [27, 31], [51, 1], 184, 32⟩
  target := ⟨[-16, -19], [33, 39], [51, 1], 184, 32⟩
  scale := 114
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_5091_ri_w0_0 ++ lg00AdvFull_0_5091_ri_w0_1 ++ lg00AdvFull_0_5091_ri_w0_2 ++
      lg00AdvFull_0_5091_ri_w0_3)]

def lg00AdvFull_0_5150_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 185, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 185, 32⟩
  target := ⟨[-13, -16], [27, 33], [41, 1], 185, 32⟩
  scale := 114
  outLog := 112
  rounded :=
    [(lg00AdvFull_0_5150_rr_w0_0 ++ lg00AdvFull_0_5150_rr_w0_1 ++ lg00AdvFull_0_5150_rr_w0_2)]

def lg00AdvFull_1_14_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-11, -15], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-19, -25], [40, 49], [49, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_14_0_ir_w0_0 ++ lg00AdvFull_1_14_0_ir_w0_1 ++ lg00AdvFull_1_14_0_ir_w0_2 ++
      lg00AdvFull_1_14_0_ir_w0_3)]

def lg00AdvFull_1_14_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [49, 1], 202, 32⟩
  lb := ⟨[-11, -15], [24, 29], [49, 1], 202, 32⟩
  target := ⟨[-19, -25], [40, 49], [49, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_14_1_ir_w0_0 ++ lg00AdvFull_1_14_1_ir_w0_1 ++ lg00AdvFull_1_14_1_ir_w0_2 ++
      lg00AdvFull_1_14_1_ir_w0_3)]

def lg00AdvFull_1_17_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-21, -23], [41, 50], [50, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_17_0_ir_w0_0 ++ lg00AdvFull_1_17_0_ir_w0_1 ++ lg00AdvFull_1_17_0_ir_w0_2 ++
      lg00AdvFull_1_17_0_ir_w0_3)]

def lg00AdvFull_1_17_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [50, 1], 203, 32⟩
  lb := ⟨[-13, -13], [25, 30], [50, 1], 203, 32⟩
  target := ⟨[-21, -23], [41, 50], [50, 1], 203, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_17_1_ir_w0_0 ++ lg00AdvFull_1_17_1_ir_w0_1 ++ lg00AdvFull_1_17_1_ir_w0_2 ++
      lg00AdvFull_1_17_1_ir_w0_3)]

def lg00AdvFull_0_6228_rr : PackedAdvice where
  la := ⟨[-13, -16], [27, 33], [71, 1], 182, 32⟩
  lb := ⟨[-14, -19], [29, 39], [71, 1], 182, 32⟩
  target := ⟨[-18, -24], [37, 49], [71, 1], 182, 32⟩
  scale := 113
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_6228_rr_w0_0 ++ lg00AdvFull_0_6228_rr_w0_1 ++ lg00AdvFull_0_6228_rr_w0_2 ++
      lg00AdvFull_0_6228_rr_w0_3 ++ lg00AdvFull_0_6228_rr_w0_4 ++ lg00AdvFull_0_6228_rr_w0_5)]

def lg00AdvFull_0_6229_ri : PackedAdvice where
  la := ⟨[-13, -16], [27, 33], [71, 1], 182, 32⟩
  lb := ⟨[-14, -19], [29, 39], [71, 1], 182, 32⟩
  target := ⟨[-18, -24], [37, 49], [71, 1], 182, 32⟩
  scale := 112
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_6229_ri_w0_0 ++ lg00AdvFull_0_6229_ri_w0_1 ++ lg00AdvFull_0_6229_ri_w0_2 ++
      lg00AdvFull_0_6229_ri_w0_3 ++ lg00AdvFull_0_6229_ri_w0_4 ++ lg00AdvFull_0_6229_ri_w0_5)]

def lg00AdvFull_0_6230_ri : PackedAdvice where
  la := ⟨[-13, -16], [27, 33], [71, 1], 183, 32⟩
  lb := ⟨[-14, -19], [29, 39], [71, 1], 183, 32⟩
  target := ⟨[-18, -24], [37, 49], [71, 1], 183, 32⟩
  scale := 112
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_6230_ri_w0_0 ++ lg00AdvFull_0_6230_ri_w0_1 ++ lg00AdvFull_0_6230_ri_w0_2 ++
      lg00AdvFull_0_6230_ri_w0_3 ++ lg00AdvFull_0_6230_ri_w0_4 ++ lg00AdvFull_0_6230_ri_w0_5)]

def lg00AdvFull_0_6231_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [59, 1], 184, 32⟩
  lb := ⟨[-14, -19], [29, 39], [59, 1], 184, 32⟩
  target := ⟨[-18, -24], [37, 49], [59, 1], 184, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_6231_rr_w0_0 ++ lg00AdvFull_0_6231_rr_w0_1 ++ lg00AdvFull_0_6231_rr_w0_2 ++
      lg00AdvFull_0_6231_rr_w0_3 ++ lg00AdvFull_0_6231_rr_w0_4)]

def lg00AdvFull_0_6232_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [59, 1], 185, 32⟩
  lb := ⟨[-14, -19], [29, 39], [59, 1], 185, 32⟩
  target := ⟨[-18, -23], [37, 47], [59, 1], 185, 32⟩
  scale := 113
  outLog := 109
  rounded :=
    [(lg00AdvFull_0_6232_rr_w0_0 ++ lg00AdvFull_0_6232_rr_w0_1 ++ lg00AdvFull_0_6232_rr_w0_2 ++
      lg00AdvFull_0_6232_rr_w0_3 ++ lg00AdvFull_0_6232_rr_w0_4)]

def lg00AdvFull_0_6350_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [41, 1], 186, 32⟩
  lb := ⟨[-8, -10], [17, 21], [41, 1], 186, 32⟩
  target := ⟨[-13, -15], [27, 31], [41, 1], 186, 32⟩
  scale := 114
  outLog := 113
  rounded :=
    [(lg00AdvFull_0_6350_rr_w0_0 ++ lg00AdvFull_0_6350_rr_w0_1 ++ lg00AdvFull_0_6350_rr_w0_2)]

def lg00AdvFull_1_21_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [45, 1], 199, 32⟩
  lb := ⟨[-10, -12], [22, 25], [45, 1], 199, 32⟩
  target := ⟨[-18, -22], [38, 45], [45, 1], 199, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_21_0_ir_w0_0 ++ lg00AdvFull_1_21_0_ir_w0_1 ++ lg00AdvFull_1_21_0_ir_w0_2 ++
      lg00AdvFull_1_21_0_ir_w0_3)]

def lg00AdvFull_1_21_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [45, 1], 199, 32⟩
  lb := ⟨[-10, -12], [22, 25], [45, 1], 199, 32⟩
  target := ⟨[-18, -22], [38, 45], [45, 1], 199, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_21_1_ir_w0_0 ++ lg00AdvFull_1_21_1_ir_w0_1 ++ lg00AdvFull_1_21_1_ir_w0_2 ++
      lg00AdvFull_1_21_1_ir_w0_3)]

def lg00AdvFull_1_22_0_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [48, 1], 202, 32⟩
  lb := ⟨[-11, -13], [23, 28], [48, 1], 202, 32⟩
  target := ⟨[-19, -23], [39, 48], [48, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_22_0_ir_w0_0 ++ lg00AdvFull_1_22_0_ir_w0_1 ++ lg00AdvFull_1_22_0_ir_w0_2 ++
      lg00AdvFull_1_22_0_ir_w0_3)]

def lg00AdvFull_1_22_1_ir : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [48, 1], 202, 32⟩
  lb := ⟨[-11, -13], [23, 28], [48, 1], 202, 32⟩
  target := ⟨[-19, -23], [39, 48], [48, 1], 202, 32⟩
  scale := 113
  outLog := 0
  rounded :=
    [(lg00AdvFull_1_22_1_ir_w0_0 ++ lg00AdvFull_1_22_1_ir_w0_1 ++ lg00AdvFull_1_22_1_ir_w0_2 ++
      lg00AdvFull_1_22_1_ir_w0_3)]

def lg00AdvFull_0_7158_rr : PackedAdvice where
  la := ⟨[-13, -15], [27, 31], [61, 1], 179, 32⟩
  lb := ⟨[-16, -15], [33, 31], [61, 1], 179, 32⟩
  target := ⟨[-17, -18], [35, 37], [61, 1], 179, 32⟩
  scale := 114
  outLog := 108
  rounded :=
    [(lg00AdvFull_0_7158_rr_w0_0 ++ lg00AdvFull_0_7158_rr_w0_1 ++ lg00AdvFull_0_7158_rr_w0_2 ++
      lg00AdvFull_0_7158_rr_w0_3 ++ lg00AdvFull_0_7158_rr_w0_4), (lg00AdvFull_0_7158_rr_w1_0 ++
      lg00AdvFull_0_7158_rr_w1_1 ++ lg00AdvFull_0_7158_rr_w1_2 ++ lg00AdvFull_0_7158_rr_w1_3 ++
      lg00AdvFull_0_7158_rr_w1_4)]

def lg00AdvFull_0_7159_ri : PackedAdvice where
  la := ⟨[-13, -15], [27, 31], [61, 1], 179, 32⟩
  lb := ⟨[-16, -15], [33, 31], [61, 1], 179, 32⟩
  target := ⟨[-17, -18], [35, 37], [61, 1], 179, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_7159_ri_w0_0 ++ lg00AdvFull_0_7159_ri_w0_1 ++ lg00AdvFull_0_7159_ri_w0_2 ++
      lg00AdvFull_0_7159_ri_w0_3 ++ lg00AdvFull_0_7159_ri_w0_4), (lg00AdvFull_0_7159_ri_w1_0 ++
      lg00AdvFull_0_7159_ri_w1_1 ++ lg00AdvFull_0_7159_ri_w1_2 ++ lg00AdvFull_0_7159_ri_w1_3 ++
      lg00AdvFull_0_7159_ri_w1_4)]

def lg00AdvFull_0_7160_ri : PackedAdvice where
  la := ⟨[-13, -15], [27, 31], [61, 1], 179, 32⟩
  lb := ⟨[-16, -15], [33, 31], [61, 1], 179, 32⟩
  target := ⟨[-17, -18], [35, 37], [61, 1], 179, 32⟩
  scale := 114
  outLog := 108
  rounded :=
    [(lg00AdvFull_0_7160_ri_w0_0 ++ lg00AdvFull_0_7160_ri_w0_1 ++ lg00AdvFull_0_7160_ri_w0_2 ++
      lg00AdvFull_0_7160_ri_w0_3 ++ lg00AdvFull_0_7160_ri_w0_4), (lg00AdvFull_0_7160_ri_w1_0 ++
      lg00AdvFull_0_7160_ri_w1_1 ++ lg00AdvFull_0_7160_ri_w1_2 ++ lg00AdvFull_0_7160_ri_w1_3 ++
      lg00AdvFull_0_7160_ri_w1_4)]

def lg00AdvFull_0_7161_rr : PackedAdvice where
  la := ⟨[-8, -10], [17, 21], [51, 1], 182, 32⟩
  lb := ⟨[-16, -15], [33, 31], [51, 1], 182, 32⟩
  target := ⟨[-17, -18], [35, 37], [51, 1], 182, 32⟩
  scale := 113
  outLog := 110
  rounded :=
    [(lg00AdvFull_0_7161_rr_w0_0 ++ lg00AdvFull_0_7161_rr_w0_1 ++ lg00AdvFull_0_7161_rr_w0_2 ++
      lg00AdvFull_0_7161_rr_w0_3), (lg00AdvFull_0_7161_rr_w1_0 ++ lg00AdvFull_0_7161_rr_w1_1 ++
      lg00AdvFull_0_7161_rr_w1_2 ++ lg00AdvFull_0_7161_rr_w1_3)]

def lg00AdvFull_0_7229_rr : PackedAdvice where
  la := ⟨[-17, -21], [35, 43], [85, 1], 177, 32⟩
  lb := ⟨[-16, -21], [33, 43], [85, 1], 177, 32⟩
  target := ⟨[-15, -20], [31, 41], [85, 1], 177, 32⟩
  scale := 113
  outLog := 108
  rounded :=
    [(lg00AdvFull_0_7229_rr_w0_0 ++ lg00AdvFull_0_7229_rr_w0_1 ++ lg00AdvFull_0_7229_rr_w0_2 ++
      lg00AdvFull_0_7229_rr_w0_3 ++ lg00AdvFull_0_7229_rr_w0_4 ++ lg00AdvFull_0_7229_rr_w0_5 ++
      lg00AdvFull_0_7229_rr_w0_6), (lg00AdvFull_0_7229_rr_w1_0 ++ lg00AdvFull_0_7229_rr_w1_1 ++
      lg00AdvFull_0_7229_rr_w1_2 ++ lg00AdvFull_0_7229_rr_w1_3 ++ lg00AdvFull_0_7229_rr_w1_4 ++
      lg00AdvFull_0_7229_rr_w1_5 ++ lg00AdvFull_0_7229_rr_w1_6), (lg00AdvFull_0_7229_rr_w2_0 ++
      lg00AdvFull_0_7229_rr_w2_1 ++ lg00AdvFull_0_7229_rr_w2_2 ++ lg00AdvFull_0_7229_rr_w2_3 ++
      lg00AdvFull_0_7229_rr_w2_4 ++ lg00AdvFull_0_7229_rr_w2_5 ++ lg00AdvFull_0_7229_rr_w2_6)]

def lg00AdvFull_0_7230_ri : PackedAdvice where
  la := ⟨[-17, -21], [35, 43], [87, 1], 177, 32⟩
  lb := ⟨[-17, -22], [35, 45], [87, 1], 177, 32⟩
  target := ⟨[-16, -20], [33, 41], [87, 1], 177, 32⟩
  scale := 113
  outLog := 108
  rounded :=
    [(lg00AdvFull_0_7230_ri_w0_0 ++ lg00AdvFull_0_7230_ri_w0_1 ++ lg00AdvFull_0_7230_ri_w0_2 ++
      lg00AdvFull_0_7230_ri_w0_3 ++ lg00AdvFull_0_7230_ri_w0_4 ++ lg00AdvFull_0_7230_ri_w0_5 ++
      lg00AdvFull_0_7230_ri_w0_6), (lg00AdvFull_0_7230_ri_w1_0 ++ lg00AdvFull_0_7230_ri_w1_1 ++
      lg00AdvFull_0_7230_ri_w1_2 ++ lg00AdvFull_0_7230_ri_w1_3 ++ lg00AdvFull_0_7230_ri_w1_4 ++
      lg00AdvFull_0_7230_ri_w1_5 ++ lg00AdvFull_0_7230_ri_w1_6), (lg00AdvFull_0_7230_ri_w2_0 ++
      lg00AdvFull_0_7230_ri_w2_1 ++ lg00AdvFull_0_7230_ri_w2_2 ++ lg00AdvFull_0_7230_ri_w2_3 ++
      lg00AdvFull_0_7230_ri_w2_4 ++ lg00AdvFull_0_7230_ri_w2_5 ++ lg00AdvFull_0_7230_ri_w2_6)]

def lg00AdvFull_0_7231_ri : PackedAdvice where
  la := ⟨[-17, -21], [35, 43], [87, 1], 177, 32⟩
  lb := ⟨[-16, -22], [33, 45], [87, 1], 177, 32⟩
  target := ⟨[-16, -21], [33, 43], [87, 1], 177, 32⟩
  scale := 113
  outLog := 106
  rounded :=
    [(lg00AdvFull_0_7231_ri_w0_0 ++ lg00AdvFull_0_7231_ri_w0_1 ++ lg00AdvFull_0_7231_ri_w0_2 ++
      lg00AdvFull_0_7231_ri_w0_3 ++ lg00AdvFull_0_7231_ri_w0_4 ++ lg00AdvFull_0_7231_ri_w0_5 ++
      lg00AdvFull_0_7231_ri_w0_6), (lg00AdvFull_0_7231_ri_w1_0 ++ lg00AdvFull_0_7231_ri_w1_1 ++
      lg00AdvFull_0_7231_ri_w1_2 ++ lg00AdvFull_0_7231_ri_w1_3 ++ lg00AdvFull_0_7231_ri_w1_4 ++
      lg00AdvFull_0_7231_ri_w1_5 ++ lg00AdvFull_0_7231_ri_w1_6), (lg00AdvFull_0_7231_ri_w2_0 ++
      lg00AdvFull_0_7231_ri_w2_1 ++ lg00AdvFull_0_7231_ri_w2_2 ++ lg00AdvFull_0_7231_ri_w2_3 ++
      lg00AdvFull_0_7231_ri_w2_4 ++ lg00AdvFull_0_7231_ri_w2_5 ++ lg00AdvFull_0_7231_ri_w2_6)]


end KAM.LG00Cert
