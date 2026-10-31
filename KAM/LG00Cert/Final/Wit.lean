/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.FormatQ
public import KAM.CertificateSharp.V2.RouteAll

/-!
# LG00-CERT final: the route-A-refined witness (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

/-- The route-A-refined witness of `lg00Cert` with classical sites (`κ` is then unused). -/
noncomputable def lg00RW : RefinedWit where
  core :=
    { Xs := (121 / 1000000000 : ℚ), kp := 3, th := (1 / 8 : ℚ), c := [(8150289 / 100000000 : ℚ),
      (31811 / 390625 : ℚ), (8140277 / 100000000 : ℚ)], cbar := [(8216807 / 100000000 : ℚ),
      (8177009 / 100000000 : ℚ), (4078519 / 50000000 : ℚ)], ctail := (8138607 / 100000000 : ℚ), sB
      := (72999739 / 50000000 : ℚ), sT := (26316231 / 125000000 : ℚ), sLt := (68500103 / 50000000 :
      ℚ), sN := (60500303 / 50000000 : ℚ), sNt := (145000699 / 100000000 : ℚ), t := (29502693 /
      250000 : ℚ), J := 20 }
  R :=
    { dh := (827 / 10 : ℚ), dx := 249, d2x := 5170, d2h := 559, bL := (137 / 100 : ℚ), bN := (121 /
      100 : ℚ), bNt := (29 / 20 : ℚ), bT := 118 }
  κ := 0
  sites := [(none, none), (none, none), (none, none)]

end KAM.LG00Cert
