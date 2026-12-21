/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Stages.Relax
public import SJSUFull.Stages.Ten
public import SJSUFull.Stages.Hundred
public import SJSUFull.Stages.Billion
public import SJSUFull.Stages.TenBillion

/-!
Using the same integer verifier with the larger norm bounds. Each
conclusion requires the actual two-sided checked prefix of n ticks.
-/

public section
noncomputable section
namespace SJSUQuadratic.Tensor
variable {n : ℕ}

theorem stagedTen (h : Both (Stages.limits 10000000) n)
    (hp : 0 < n) (hn : n ≤ 40000000) : SJSUFeed.Region n (1/10^17) :=
  Stages.region h (Stages.compatible _ _) Stages.Ten.stage1 Stages.Ten.cover hp hn

theorem stagedHundred (h : Both (Stages.limits 100000000) n)
    (hp : 0 < n) (hn : n ≤ 400000000) : SJSUFeed.Region n (1/10^19) :=
  Stages.region h (Stages.compatible _ _) Stages.Hundred.stage1 Stages.Hundred.cover hp hn

theorem stagedBillion (h : Both (Stages.limits 1000000000) n)
    (hp : 0 < n) (hn : n ≤ 4000000000) : SJSUFeed.Region n (1/10^21) :=
  Stages.region h (Stages.compatible _ _) Stages.Billion.stage1 Stages.Billion.cover hp hn

theorem stagedTenBillion (h : Both (Stages.limits 10000000000) n)
    (hp : 0 < n) (hn : n ≤ 40000000000) : SJSUFeed.Region n (1/10^24) :=
  Stages.region h (Stages.compatible _ _) Stages.TenBillion.stage1 Stages.TenBillion.cover hp hn

end SJSUQuadratic.Tensor
end
