/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Theorem1
public import LG00.TP.Packed
public import LG00.TPP.Packed

/-!
# LG00

The kernel-checked KAM tori of Locatelli–Giorgilli's secular Sun–Jupiter–Saturn model (application
package `kam-lg00`, decision D51). The root of the default library
`LG00`, the LG00 release (LG00-RELEASE): `LG00.Confinement.lg00_confinement` (kamx-conf) and
the two torus theorems `LG00.TP.lg00_kamTorus`, `LG00.TPP.lg00_kamTorus` (with the names the
confinement assembly reads, `LG00.<T>.Packed`), by the packed jet route at LG00's own
constants. Its import closure is the release (`RELEASE_MODULES.txt`, `RELEASE_MANIFEST.tsv`);
the landed route's modules are not part of it.
-/
