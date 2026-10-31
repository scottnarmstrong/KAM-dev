/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Balls.All
public import KAM.LG00Cert.Data.Cert

/-!
# LG00: a part of the disc-pass bounds (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00HB_d3row1 :
    decide (sumRangeQ 4 (fun b => sumRangeQ 4 (fun e =>
          slotMagQ lg00BallAcc40.reverse (((lg00Jet.d3.getD 1 []).getD b []).getD e 0)))
          ≤ lg00Cert.params.M) = true := by
  decide +kernel

end KAM.LG00Cert
