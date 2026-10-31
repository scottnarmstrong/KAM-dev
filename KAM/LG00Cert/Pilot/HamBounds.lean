/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.Pilot.JetBridge
public import KAM.LG00Cert.Kernel.Bridges

/-!
# LG00-CERT pilot: `HamBounds`
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00_hamBounds : checkHamBounds lg00Cert = true :=
  checkHamBounds_of_jet lg00Ham_jet (by decide +kernel)

end KAM.LG00Cert
