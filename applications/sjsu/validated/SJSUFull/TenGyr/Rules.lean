/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Feed.Scan
public import SJSUFull.TenGyr.Interval

/-!
Repair two auxiliary polynomials in a proposed jet before checking it.
The grid for the trajectory and the format of checkpoints stay unchanged.
The correctness proof uses only the subsequent tests. It does not assume
that the approximation procedure succeeds or rounds in any particular way.
-/

public section
namespace SJSUReplay.TenGyr

/-- Unpack signed base-2^608 coefficients. The later square test also
detects omitted or incorrectly decoded coefficients. -/
@[expose, noinline] def coefficients (x : Int) : Array Int := Id.run do
  let mut result := Array.emptyWithCapacity 161
  let mut u := x
  for _ in [:161] do
    let q := (u + 2^607) >>> 608
    result := result.push (u - (q <<< 608))
    u := q
  return result

/-- Solve the coefficient equations for the inverse-cube factor,
starting with an integer square root of the proposed constant term. -/
@[expose, noinline] def improve (d : Pair) (r : Edge) : Edge := Id.run do
  let s := coefficients (square d)
  let a := s[0]?.getD 0
  let lead := Nat.sqrt ((solar.natAbs^2 <<< 1024)/a.toNat^3)
  let mut w : Array Int := (Array.emptyWithCapacity 79).push lead
  for n in [1:79] do
    let mut b : Int := 0
    for k in [1:n+1] do
      b := b + ((2*n+k : Nat) : Int) * s[k]?.getD 0 * w[n-k]?.getD 0
    w := w.push (-b / (2*(n : Int)*a))
  return ⟨s.toList,w.toList,r.jac⟩

/-- Form the three Sun terms and the three unordered planet pairs once. -/
@[expose, noinline] def upgrade (d : Jet) : Jet :=
  let x := (coded 607 d.x).get
  let f := tab3 fun i => improve (x i) (d.sun i)
  let u := improve (offset x 0 1) (d.pair 0 1)
  let v := improve (offset x 0 2) (d.pair 0 2)
  let w := improve (offset x 1 2) (d.pair 1 2)
  ⟨d.x,d.y,f.get,fun i k => if i = 0 then if k = 1 then u else v else w⟩

@[expose] def design : Giga.Plan := ⟨4000000,100000000000⟩

/-- At a 2,500-year boundary allow 2^19 position or velocity units on
the 160-bit grid and 2^29 units per frame entry on the 96-bit grid. -/
@[expose] def nearby (a b : Vertex) : Bool :=
  all12 fun i => decide ((a.z i-b.z i).natAbs ≤ 2^19) &&
    all12 fun j => decide ((a.f i j-b.f i j).natAbs ≤ 2^29)

end SJSUReplay.TenGyr

namespace SJSUFeed
open SJSUReplay

@[expose] def tenGyr : Rules :=
  ⟨Giga.vertex TenGyr.design,fun d => TenGyr.interval (TenGyr.upgrade d),TenGyr.nearby⟩

end SJSUFeed
