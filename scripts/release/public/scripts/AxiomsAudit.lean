/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

import LG00Audit

/-! The axioms of the theorems about the complete certificates (the three theorems, and the static
check and the Hamiltonian bounds of each certificate): `lake env lean scripts/AxiomsAudit.lean`. -/

#print axioms LG00.Confinement.lg00_confinement_audited
#print axioms LG00.TP.lg00_kamTorus_audited
#print axioms LG00.TPP.lg00_kamTorus_audited
#print axioms LG00Audit.TP.conf_static_audited
#print axioms LG00Audit.TP.conf_hamBounds_audited
#print axioms LG00Audit.TPP.conf_static_audited
#print axioms LG00Audit.TPP.conf_hamBounds_audited
