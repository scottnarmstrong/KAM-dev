/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Block

/-!
# Small kernel tests of the Taylor × Fourier tables (default build, cheap)

The pair table of the truncated square of a model of degree `≤ 1` in one slow variable
(`M = 2`, monomials `1, u`): output `1` from `(0, 0)`, output `u` from `(0, 1), (1, 0)`, the pair
`(1, 1)` (degree `2`) truncated. A repeated pair, a missing pair and a wrong sum are refused.
-/

public section

namespace KAM.CertificateSharp.PackedTF.Tests

open KAM.CertificateSharp.PackedTF

/-- The pairs of the two outputs. -/
def pg1 : List (List (ℕ × ℕ)) := [[(0, 0)], [(0, 1), (1, 0)]]

/-- The monomials `1, u`. -/
def mons1 : List (List ℕ) := [[0], [1]]

theorem partOk_square :
    partOk 2 ((List.range 2).flatMap (fun k => pg1.getD k []) ++ [(1, 1)]) = true := by
  decide +kernel

theorem pgOk_square : pgOk 1 2 (fun k => mons1.getD k []) (fun k => pg1.getD k []) = true := by
  decide +kernel

theorem partOk_repeated : partOk 2 [(0, 0), (0, 1), (0, 1), (1, 1)] = false := by
  decide +kernel

theorem partOk_missing : partOk 2 [(0, 0), (0, 1), (1, 0)] = false := by
  decide +kernel

theorem pgOk_wrong : pgOk 1 2 (fun k => mons1.getD k []) (fun _ => [(0, 0)]) = false := by
  decide +kernel

end KAM.CertificateSharp.PackedTF.Tests
