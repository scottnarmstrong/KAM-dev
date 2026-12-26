/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Feed.Result
import Mathlib.Tactic.NormNum

/-!
# Shorter summation for the ten- and hundred-million-year traces

The number of blocks enters only the error budget. The tests on the
vertices, intervals and joins do not change. The premises match the types of the
checked traces in the final sources of the 24 and 26 December receipts.
-/
public section
noncomputable section
open SJSUReplay SJSUReplay.Giga SJSUAnalysis

namespace SJSUFeed.TenMillion

@[expose] def short : Plan := ⟨4000,11000000000⟩

theorem same : long short = long billion := rfl

theorem fit : Fits short 11003000000 (11884/10^23) (108/10^31) := by
  constructor
  · constructor <;> norm_num [short]
  all_goals norm_num [short,Plan.ticks,restart,ordinary,price,delta,forcing,ell]

theorem wider (checked : Both (long billion) 40000000) :
    Region 40000000 (108/10^31) :=
  longRegion fit checked (by decide)

#print axioms fit
#print axioms wider
end SJSUFeed.TenMillion

namespace SJSUFeed.HundredMillion

@[expose] def short : Plan := ⟨40000,11000000000⟩

theorem same : long short = long billion := rfl

theorem fit : Fits short 11003000000 (11884/10^24) (108/10^32) := by
  constructor
  · constructor <;> norm_num [short]
  all_goals norm_num [short,Plan.ticks,restart,ordinary,price,delta,forcing,ell]

theorem wider (checked : Both (long billion) 400000000) :
    Region 400000000 (108/10^32) :=
  longRegion fit checked (by decide)

#print axioms fit
#print axioms wider
end SJSUFeed.HundredMillion
end
end
