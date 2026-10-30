# LG00-PREP handoff: the LG00 certificate's data generator (P1) and Diophantine lemma (P2)

Brief: `/home/scott/kam-tools/briefs/LG00-PREP.md` (Opus). Branch `lg00-prep`, from `sharp-v2` at ab5a54e9.
LOCAL-COMMON and the AGENTS.md hard rules apply. No certificate was run in the kernel. No SO-owned path was edited:
the SO mirror `scripts/spin_orbit/{sofx_*,adv_jet,hpfft,toy_arith}.py` was imported read-only. The deliverable is
`docs/explorations/lg00-prep.md`.

## Answer

⟨ANSWER⟩

## Files

- **Lean (P2, namespace `KAM.Planetary.LG00`, generic part in `KAM.Planetary.LG00.CF`):**

  | File | Lines | Content |
  |---|---:|---|
  | `KAM/Planetary/LG00/ContFrac.lean` | 241 | continued-fraction step on (P + Q√5)/R, chain checker, convergent formulas, golden tail, Möbius form |
  | `KAM/Planetary/LG00/CFCertificate.lean` | 445 | Legendre reduction, Cassini tail bound, `CFData` with `check` and soundness `CFData.isDiophantine` |
  | `KAM/Planetary/LG00/Frequency.lean` | 176 | `rP`, `rPP`; `isDiophantine_rP` (9/40) and `isDiophantine_rPP` (7/100); `rP_eq_moebius`, `rPP_eq_moebius` (LG00 eq. (51)); the scaled corollaries `isDiophantine_smul_rP`, `isDiophantine_smul_rPP` |

  `KAM.lean` was regenerated (`python3 scripts/gen_root_imports.py`, 3 imports). This branch predates D43, so
  there is no `KAM/Root`.
- **Python (P1, `scripts/sjs/lg00/`):**
  - `lg00_cf.py`: exact continued fractions of Γ′ and Γ″ (`results/lg00_cf.json`, P2's data).
  - `lg00_chart.py`: rational symplectic Q, exact H′ = H(11)∘T, the action–angle table, and the `HamExpr` in two
    forms: **sqrt** (default; the landed `HamExpr.sqrt` of (2I₁)(2I₂), so the Hamiltonian is h̃ = (κ/ℓ)·H(11)∘Ψ
    itself) and **taylor** (h_K, K = 19, with its remainder bound).
  - `lg00_hptorus.py`: the multiprecision torus of h̃ (sqrt form: exact integer square roots) or of h_K (520-bit
    residuals, double-precision Haro–Luque corrections, noise control, exact reversibility, optional warm start).
  - `lg00_sqrtmirror.py`: the `sqrt` primitive for the SO mirror, which has none: the jet node (`DiffNodeSqrt.lean`),
    `ballSqrt`, the `.sqrt` compose step with `sqrtWitnessRadius`, installed in-process by wrapping three mirror
    functions (no SO file edited); and the square-root and reciprocal witnesses along the torus.
  - `lg00_gen.py`: every `TorusCertificate` field as SO-mirror objects (for the sqrt form also `wit.sqrtWit` and
    `wit.invWit`), and the dry run of `checkTorusCertificateSharp`.
  - `lg00_sharp.py`: an exact mirror of `sharpTest` (ConstantsQ.lean, `cRRQ`).
- **Results:** `results/lg00_dryrun_L{8,18,36}.{json,log}` and `results/lg00_hptorus_N*.log`. The torus pickles
  (13–50 MB) are not committed; `lg00_hptorus.py 256 8` rebuilds them in 6 minutes.
- **Documents:** `docs/explorations/lg00-prep.md` (the deliverable) and this handoff.

## Checks run and their output

- **P2 targeted builds** (one niced process at a time):
  - `nice -n 5 lake build KAM.Planetary.LG00.ContFrac` → `Build completed successfully (1929 jobs)`;
  - `… CFCertificate` → `(2216 jobs)`;
  - `… Frequency` → `Build completed successfully (2219 jobs).`, re-run by me after integration with the same
    output;
  - no warnings.
- **`#print axioms`** (`.drafts/lg00_freq_axioms.lean`, run by me with `nice -n 5 lake env lean`): for
  `isDiophantine_rP`, `isDiophantine_rPP`, `isDiophantine_smul_rP`, `isDiophantine_smul_rPP`, `rP_eq_moebius`,
  `rPP_eq_moebius` and `CF.CFData.isDiophantine`, every one depends on `[propext, Classical.choice, Quot.sound]`.
- **Non-vacuity** (the agent's probe, deleted): the same `decide +kernel` test fails at γ = 2251/10000 (Γ′) and
  718/10000 (Γ″), and passes at 22509/100000 and 7178/100000.
- **Name clashes (orchestrator rule).**
  - All 50 new declarations are in `KAM.Planetary.LG00` or `KAM.Planetary.LG00.CF`; no other module declares or
    opens these namespaces.
  - A grep of the fully qualified names over `KAM/**/*.lean` finds no hits outside the three files.
  - Nothing is declared in `KAM`, `KAM.CertificateSharp`, `Real` or `Nat`.
- **Lean hygiene.** No line over 100 characters, the largest file is 445 lines, and there is no `sorry`, `axiom`,
  `native_decide` or heartbeat override. Every kernel `decide` runs on lists of at most about 30 items, far below the
  8 GB rule, and no kernel test was added.
- **`sh scripts/lint_sources.sh`** exits 1, with nothing from this package:
  - `Lean files over 1500 lines: KAM.lean`: generated, and this branch is from before D43's root split (the
    integrator regenerates it);
  - `check_lean_modules: PASS (1555 Lean files, 0 comparator configurations)`;
  - `FROZEN-ANCHOR GUARD OK`;
  - the ABI step failed on the missing `KAM/Frozen/Planetary/Theorems/FixedSunPlanetaryKAM.olean` (the known
    worktree failure);
  - no line-length findings.
- **P1.**
  - `lg00_cf.py`: Γ′ is [0; 1, 1, 3, 1, 1, 6, 2, 1, 2, 1, 1, 2, 1, 2, 1, 6, 4, 1, 4, 2 | 1, 1, …] (21 + golden), and
    the infimum over the convergents is 0.2250971845 at q = 28053. Γ″ has 18 quotients plus the golden tail, with
    infimum 0.0717898080 at q = 264. The Möbius matrix equals LG00's (a, b, c, d), det −1 / +1.
  - `lg00_chart.py`: H′ has 69 monomials, its quadratic part is diagonal up to 3·10⁻²⁰, and the table has 69 cosine
    terms. The sines cancel exactly, which the script asserts.
  - `lg00_sharp.py` against `thresholds.sharp(iso)` at the scout's point: log₁₀ T = −31.049403659064 in both;
    cRRQ(2, 1) = 0.31631, against cohConstR = 0.31628.
  - `lg00_hptorus.py 512 6`: residual 1.5·10⁻¹⁷ → 1.2·10⁻³⁰ → 2.2·10⁻⁴³ → 1.9·10⁻⁵⁴ → 8.4·10⁻⁶⁰ → 8.3·10⁻⁶⁰
    rad/yr. ⟨h_K(K)⟩ = −1.69867157646070233·10⁻⁷, inside LG00's (52).
  - ⟨DRYCHECKS⟩

## Uncertainties

- **The dry run is the SO track's Python mirror** (`sofx_*`, aligned with the landed checker by SO-PYALIGN and
  SO-DATA-1), not the kernel.
  - The jet is the mirror `adv_jet.py`, not one extracted from Lean.
  - `checkInvariance` and `checkEnergy` share one `cfgFull` compose (their bodies are reproduced verbatim). Gram and
    Torsion are rerun or re-evaluated with the final parameters on the stored models.
- **`sharpTest` is my transcription** of `ConstantsQ.lean`. It agrees with `thresholds.sharp` to 12 digits;
  transcription errors would show in the kernel run.
- **The torus** is numerical (mixed-precision Newton, reversibility imposed). The resonant-direction floor and the
  N = 256/512 discrepancy (§4 of the document) are unexplained; an N = 1024 check was stopped at 9 GB.
- **The truncation-error table** that predicts a 0.69-order sharp margin at L = 36 is an independent high-precision
  computation calibrated to the mirror at L = 12 (the factor 2π of the angle rows). Only the mirror's own run at
  L = 36 is the check.
- **The sqrt form is checked in Python only.**
  - Its mirror (`lg00_sqrtmirror.py`) is my transcription of the Lean. The jet node agrees op for op with sharp-v2's
    Lean-checked `lock_jet.py` (7 816 slots), the ham bounds agree with sharp-v2's `lock_balls.py` to 10⁻⁷, and the
    toy outcomes of `Tests/Sqrt.lean` are reproduced. `sqrtWitnessRadius` has no independent check.
  - This branch's Lean (base ab5a54e9) has no `sqrt`; the kernel run needs sharp-v2 or later.
- **The identity c.ham.eval = (κ/ℓ)·H(11)∘Ψ** that makes the sqrt-form theorem a theorem about (11) is not proved in
  Lean here (P6); it is algebraic (69 monomials, principal roots, Re 2I_j > 0 on D).
- **The Taylor form** (option) gives a theorem about h_K, not (11). Its remainder bound (1.4·10⁻²² absolute,
  1.5·10⁻²³ relative) uses a floating-point bound for e^{2πρ_H|k|} (rational, rounded up, plus 10⁻⁹).
- **Parameters** (ρ, μ, κ, ℓ) are the scout's optimum. They were not re-optimized on the checker's actual M and σ's,
  so the threshold might improve.
- **Kernel cost of the full certificate:** not measured here; the scout's estimate stands. Note the Python mirror's
  quadratic growth (§4), which the D34 kernel route does not share.

## Suspected errata and deviations

**Pinned sources: none new.** LG00's data and eq. (51) passed every check; P2 re-verifies (51) in Lean.

**Observations for the SO track (no edit made):**
- **`CertPoly.mulPacked`** (`KAM/Certificate/Poly/MulPacked.lean:409`) concatenates its four real parts without
  merging. For non-reversible data with complex coefficients on both factors, the downstream merges cannot cancel and
  the certified radii explode: every LG00 witness got 1–100 before the reversibility projection. A merge would remove
  the hazard; LG00 avoids it by exact reversibility.
- **The landed checker composes the whole jet:** 8 588 slots with 852 genuine products, about 4.4 times the demanded
  ones, as SHARP-CERTSIDE noted for the Moon.

**Our own material:**
- The brief's "Taylor model at K = 19 with its remainder bound stated explicitly" is done.
- The brief speaks of "enough digits for L = 36": the dry run says the truncation must be L = 36 **with witnesses at
  L + 6 digits**.

**Deviations:**
- The L = 36 dry run caps the kept set at |k|₁ ≤ 130, because of the resonant-direction and cut-edge values (§4 of
  the document).
- Witnesses were at L + 2 in the L = 8, 18 and 36 runs; the generator's default is now L + 6.
- The Gram inverse is at 48 bits and the torsion inverse at 40 bits, as SO-DATA-1.
- No `FreqEncloses` Lean lemma for the box: it depends on P4's final κ and s, and is a short `norm_num` lemma as for
  the lunar box.
