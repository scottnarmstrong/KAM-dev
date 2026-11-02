/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Certificate.Defs

/-!
# The static check depends only on the fields it reads

`checkStatic` reads a certificate's parameters, frequency box, domain (centre and radius), the
two weights, the exponential data and the enclosure of `π`: two certificates that agree on these
fields pass it together (`checkStatic_congr`, for any two certificates).
-/

@[expose] public section

namespace LG00Audit

open KAM KAM.Certificate

theorem checkStatic_congr {n : ℕ} {α : Type} [CertArith α] {c c' : TorusCertificate n α}
    (hp : c.params = c'.params) (hf : c.freqBox = c'.freqBox) (hce : c.centre = c'.centre)
    (hr : c.radius = c'.radius) (hw : c.weight = c'.weight) (hh : c.expHalvings = c'.expHalvings)
    (ho : c.expOrder = c'.expOrder) (hwh : c.weightH = c'.weightH) (hpi : c.piEnc = c'.piEnc) :
    checkStatic c = checkStatic c' := by
  unfold checkStatic
  rw [hp, hf, hce, hr, hw, hh, ho, hwh, hpi]

end LG00Audit
