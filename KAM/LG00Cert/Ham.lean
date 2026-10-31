/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Coeffs0
public import KAM.LG00Cert.Coeffs1
public import KAM.Certificate.Expr.Basic

/-!
# The LG00 Hamiltonian (generated)

The `HamExpr` of the certificate (sqrt form).
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- LG00's secular Hamiltonian (11) in the certificate's chart, sqrt form:
`(κ/ℓ) [A + 2 s₁ s₂ √(1 + x₁) √(1 + x₂) B]` (`lg00_chart.Chart.hamexpr`). -/
def lg00Ham : HamExpr 2 :=
  (.mul (.const (160000000 / 3 : ℚ)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.const 0) (.mul (.add (.const (8306681881 / 12500000000000 : ℚ)) (.mul (.const (3 / 500 : ℚ))
    (.action 1))) (.add (.const lgC0) (.mul (.const lgC1) (.cosMode [0, 2]))))) (.mul (.pow (.add
    (.const (8306681881 / 12500000000000 : ℚ)) (.mul (.const (3 / 500 : ℚ)) (.action 1))) 2) (.add
    (.add (.const lgC2) (.mul (.const lgC3) (.cosMode [0, 2]))) (.mul (.const lgC4) (.cosMode [0,
    4]))))) (.mul (.pow (.add (.const (8306681881 / 12500000000000 : ℚ)) (.mul (.const (3 / 500 :
    ℚ)) (.action 1))) 3) (.add (.add (.add (.const lgC5) (.mul (.const lgC6) (.cosMode [0, 2])))
    (.mul (.const lgC7) (.cosMode [0, 4]))) (.mul (.const lgC8) (.cosMode [0, 6]))))) (.mul (.add
    (.const (64009 / 50000000 : ℚ)) (.mul (.const (3 / 500 : ℚ)) (.action 0))) (.add (.const lgC9)
    (.mul (.const lgC10) (.cosMode [2, 0]))))) (.mul (.mul (.add (.const (64009 / 50000000 : ℚ))
    (.mul (.const (3 / 500 : ℚ)) (.action 0))) (.add (.const (8306681881 / 12500000000000 : ℚ))
    (.mul (.const (3 / 500 : ℚ)) (.action 1)))) (.add (.add (.add (.add (.const lgC11) (.mul
    (.const lgC12) (.cosMode [0, 2]))) (.mul (.const lgC13) (.cosMode [2, -2]))) (.mul (.const
    lgC14) (.cosMode [2, 0]))) (.mul (.const lgC15) (.cosMode [2, 2]))))) (.mul (.mul (.add (.const
    (64009 / 50000000 : ℚ)) (.mul (.const (3 / 500 : ℚ)) (.action 0))) (.pow (.add (.const
    (8306681881 / 12500000000000 : ℚ)) (.mul (.const (3 / 500 : ℚ)) (.action 1))) 2)) (.add (.add
    (.add (.add (.add (.add (.add (.const lgC16) (.mul (.const lgC17) (.cosMode [0, 2]))) (.mul
    (.const lgC18) (.cosMode [0, 4]))) (.mul (.const lgC19) (.cosMode [2, -4]))) (.mul (.const
    lgC20) (.cosMode [2, -2]))) (.mul (.const lgC21) (.cosMode [2, 0]))) (.mul (.const lgC22)
    (.cosMode [2, 2]))) (.mul (.const lgC23) (.cosMode [2, 4]))))) (.mul (.pow (.add (.const (64009
    / 50000000 : ℚ)) (.mul (.const (3 / 500 : ℚ)) (.action 0))) 2) (.add (.add (.const lgC24) (.mul
    (.const lgC25) (.cosMode [2, 0]))) (.mul (.const lgC26) (.cosMode [4, 0]))))) (.mul (.mul (.pow
    (.add (.const (64009 / 50000000 : ℚ)) (.mul (.const (3 / 500 : ℚ)) (.action 0))) 2) (.add
    (.const (8306681881 / 12500000000000 : ℚ)) (.mul (.const (3 / 500 : ℚ)) (.action 1)))) (.add
    (.add (.add (.add (.add (.add (.add (.const lgC27) (.mul (.const lgC28) (.cosMode [0, 2])))
    (.mul (.const lgC29) (.cosMode [2, -2]))) (.mul (.const lgC30) (.cosMode [2, 0]))) (.mul
    (.const lgC31) (.cosMode [2, 2]))) (.mul (.const lgC32) (.cosMode [4, -2]))) (.mul (.const
    lgC33) (.cosMode [4, 0]))) (.mul (.const lgC34) (.cosMode [4, 2]))))) (.mul (.pow (.add (.const
    (64009 / 50000000 : ℚ)) (.mul (.const (3 / 500 : ℚ)) (.action 0))) 3) (.add (.add (.add (.const
    lgC35) (.mul (.const lgC36) (.cosMode [2, 0]))) (.mul (.const lgC37) (.cosMode [4, 0]))) (.mul
    (.const lgC38) (.cosMode [6, 0]))))) (.mul (.mul (.const (23058673 / 25000000000 : ℚ)) (.mul
    (.sqrt (.add (.const 1) (.mul (.const (300000 / 64009 : ℚ)) (.action 0)))) (.sqrt (.add (.const
    1) (.mul (.const (75000000000 / 8306681881 : ℚ)) (.action 1)))))) (.add (.add (.add (.add (.add
    (.add (.const 0) (.add (.mul (.const lgC39) (.cosMode [1, -1])) (.mul (.const lgC40) (.cosMode
    [1, 1])))) (.mul (.add (.const (8306681881 / 12500000000000 : ℚ)) (.mul (.const (3 / 500 : ℚ))
    (.action 1))) (.add (.add (.add (.mul (.const lgC41) (.cosMode [1, -3])) (.mul (.const lgC42)
    (.cosMode [1, -1]))) (.mul (.const lgC43) (.cosMode [1, 1]))) (.mul (.const lgC44) (.cosMode
    [1, 3]))))) (.mul (.pow (.add (.const (8306681881 / 12500000000000 : ℚ)) (.mul (.const (3 / 500
    : ℚ)) (.action 1))) 2) (.add (.add (.add (.add (.add (.mul (.const lgC45) (.cosMode [1, -5]))
    (.mul (.const lgC46) (.cosMode [1, -3]))) (.mul (.const lgC47) (.cosMode [1, -1]))) (.mul
    (.const lgC48) (.cosMode [1, 1]))) (.mul (.const lgC49) (.cosMode [1, 3]))) (.mul (.const
    lgC50) (.cosMode [1, 5]))))) (.mul (.add (.const (64009 / 50000000 : ℚ)) (.mul (.const (3 / 500
    : ℚ)) (.action 0))) (.add (.add (.add (.mul (.const lgC51) (.cosMode [1, -1])) (.mul (.const
    lgC52) (.cosMode [1, 1]))) (.mul (.const lgC53) (.cosMode [3, -1]))) (.mul (.const lgC54)
    (.cosMode [3, 1]))))) (.mul (.mul (.add (.const (64009 / 50000000 : ℚ)) (.mul (.const (3 / 500
    : ℚ)) (.action 0))) (.add (.const (8306681881 / 12500000000000 : ℚ)) (.mul (.const (3 / 500 :
    ℚ)) (.action 1)))) (.add (.add (.add (.add (.add (.add (.add (.mul (.const lgC55) (.cosMode [1,
    -3])) (.mul (.const lgC56) (.cosMode [1, -1]))) (.mul (.const lgC57) (.cosMode [1, 1]))) (.mul
    (.const lgC58) (.cosMode [1, 3]))) (.mul (.const lgC59) (.cosMode [3, -3]))) (.mul (.const
    lgC60) (.cosMode [3, -1]))) (.mul (.const lgC61) (.cosMode [3, 1]))) (.mul (.const lgC62)
    (.cosMode [3, 3]))))) (.mul (.pow (.add (.const (64009 / 50000000 : ℚ)) (.mul (.const (3 / 500
    : ℚ)) (.action 0))) 2) (.add (.add (.add (.add (.add (.mul (.const lgC63) (.cosMode [1, -1]))
    (.mul (.const lgC64) (.cosMode [1, 1]))) (.mul (.const lgC65) (.cosMode [3, -1]))) (.mul
    (.const lgC66) (.cosMode [3, 1]))) (.mul (.const lgC67) (.cosMode [5, -1]))) (.mul (.const
    lgC68) (.cosMode [5, 1]))))))))

end KAM.LG00Cert
