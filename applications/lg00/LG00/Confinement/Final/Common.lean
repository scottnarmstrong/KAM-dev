/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.TP.Final.Conf
public import LG00.TPP.Final.Conf
public import LG00.Box.Data

/-!
# LG00-CONF final assembly: CF1, RB1–RB4 (the rational checks of both tori and the box)

`conf_commonChecks`: the statement of LG00-T2's `LG00.conf_common` (`LG00/ConfCommon.lean`),
decided in the kernel, without the box disc pass in the same module.
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM KAM.Certificate LG00

/-- **CF1, RB1–RB4** of the two certificates and the box. -/
theorem conf_commonChecks :
    checkConfCommon LG00.TP.lg00Cert LG00.TPP.lg00Cert LG00.TP.lg00ConfData
      LG00.TPP.lg00ConfData lg00ConfBox = true := by
  decide +kernel

end LG00.Confinement
