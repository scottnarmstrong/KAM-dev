# LG00-PREP: the data generator and the Diophantine lemma for the LG00 certificate

30 October 2026, branch `lg00-prep`. This package covers P1 (the data generator, in Python) and P2 (the Diophantine
lemma, in Lean) of `docs/explorations/sjs-lg00-scout.md` §5. No certificate is run in the kernel: P4 waits for the
owner and for the v2 certifier (SHARP2-C6).

**P2 is proved.** LG00's two frequency ratios are Diophantine with τ = 1 at near-optimal constants:
- `isDiophantine_rP : IsDiophantine (9/40) 1 ![rP, 1]` for Γ′ (infimum 0.22510);
- `isDiophantine_rPP : IsDiophantine (7/100) 1 ![rPP, 1]` for Γ″ (infimum 0.07179);
- scaled versions of both, and LG00's eq. (51) as an identity.

The proof is Legendre's theorem, the explicit convergents and a golden tail; it uses the standard axioms only and
three files (862 lines).

**P1 is a working generator and dry run.**
- **Data.** It emits every `TorusCertificate` field for the sharp certifier:
  - **the Hamiltonian (11) itself**, through the landed `sqrt` node: h̃ = (κ/ℓ)·[A + 2s₁s₂√(1+x₁)√(1+x₂)·B] =
    (κ/ℓ)·H(11)∘Ψ in an explicit canonical chart Ψ. This is the default since the orchestrator's note that `sqrt`
    had landed (§5). The degree-19 Taylor model h_K remains an option (`form="taylor"`);
  - a multiprecision torus of h̃, with residual 7·10⁻⁶⁰ rad/yr;
  - 24 character witnesses, two square-root and two reciprocal witnesses, the Gram and torsion inverses, the
    frequency box and the parameters.
- **The dry run** runs every check of `checkTorusCertificateSharp` in exact arithmetic through the SO track's
  mirror of the landed checker (extended here by the `sqrt` primitive), plus an exact transcription of `sharpTest`.
  - At L = 8 and L = 18 all seven landed sub-checks pass in both forms, and the sharp test fails as it must.
  - The sharp threshold on the generator's own data is 9.1·10⁻³³ (10^−32.04) for h̃ and 1.32·10⁻³² (10^−31.88) for
    h_K. The `sqrt` ball rule is looser than the Taylor polynomial's, which raises M from 4800 to 5170.
  - **An independent 520-bit computation of the truncation error puts L = 36 at 2.7·10⁻³³, 0.53 orders inside the
    threshold for h̃** (0.69 for h_K), with witnesses at L + 6 digits.
  - ⟨SUM36⟩
- **Two findings were needed to get there.**
  - **Exact reversibility of the data.** The landed packed product does not merge its four real parts, so
    complex-coefficient witnesses lose all cancellation (radii 1–100).
  - **Noise control of the multiprecision Newton.** With both, convergence becomes quadratic.

**The certified statement** (§5) is then a theorem about LG00's (11) itself, in the explicit canonical chart Ψ (normal
modes with a rational matrix, action–angle variables, a time scale): a KAM torus at LG00's frequency ratio Γ′ on the
certificate's energy level E₀, which is close to (not equal to) the energy of the Jupiter–Saturn data (AUDIT-LG00-PROOF-1
F1: matching the Table 3 energy is open, LG00-T2). With the Taylor model it would only be about a polynomial within
10⁻²² of (11).

## 1. P2: LG00's frequency directions are Diophantine (Lean, proved)

| Theorem (namespace `KAM.Planetary.LG00`) | Statement |
|---|---|
| `isDiophantine_rP` | `IsDiophantine (9/40 : ℚ) 1 ![rP, 1]`, `rP = (40910990645045 + √5)/72803604474722` |
| `isDiophantine_rPP` | `IsDiophantine (7/100 : ℚ) 1 ![rPP, 1]`, `rPP = (19011945873543 − √5)/33685634671322` |
| `rP_eq_moebius`, `rPP_eq_moebius` | `rP = (5797287 + 2625484 g)/(10316626 + 4672209 g)`, likewise Γ″, with g = (√5 − 1)/2: LG00 eq. (51) |
| `isDiophantine_smul_rP`, `isDiophantine_smul_rPP` | `IsDiophantine (9/40·|c|) 1 (c • ![rP, 1])`, and (7/100) for Γ″ |
| `CF.CFData.isDiophantine` | the generic soundness of the continued-fraction checker |

- **The constants are near-optimal.** The infima of |k|₁|k·(r, 1)| are 0.2250971845… (Γ′, at the convergent
  15764/28053) and 0.0717898080… (Γ″, at 149/264). Those values are numerical (`lg00_cf.py`, 120 digits); Lean
  proves only the lower bounds 9/40 and 7/100. The same kernel test fails at γ = 2251/10000 and 718/10000.
- **The proof** (Legendre's theorem `Real.exists_rat_eq_convergent`, explicit convergents, a golden tail):
  - The complete quotients of r are (P + Q√5)/R. Each continued-fraction step (floor, then the reciprocal of the
    fractional part) is checked in the kernel by two integer identities and rational bounds on √5.
  - After the prefix (21 partial quotients for Γ′, 18 for Γ″) the complete quotient is exactly φ, so the tail
    convergents are LG00's own Möbius map (a, b; c, d) applied to Fibonacci ratios.
  - The tail is bounded by Cassini, with a margin of about 1.8× (Γ′) and 6× (Γ″). The prefix convergents are
    checked against an enclosure of r.
  - The data comes from `scripts/sjs/lg00/results/lg00_cf.json` but is not trusted: `decide +kernel` checks it.
- **Files.**

  | File | Lines | Content |
  |---|---:|---|
  | `KAM/Planetary/LG00/ContFrac.lean` | 241 | generic step machinery |
  | `KAM/Planetary/LG00/CFCertificate.lean` | 445 | Legendre reduction, tail bound, checker and soundness |
  | `KAM/Planetary/LG00/Frequency.lean` | 176 | the data and the theorems |

  All axioms are standard.
- **The certificate's frequency** is ω* = (κ/s)ω₂(r′, 1), with ω₂ = −0.000259234375151694060 (LG00's centre of
  the Γ′ range), κ = 160000 the time scale and s = 1 + 10⁻⁶ the iso ray scalar. Its Diophantine premise is
  `isDiophantine_smul_rP` at c = κω₂/s: γ = (9/40)|κω₂|/s. The certificate's rational frequency box encloses ω*
  through a √5 enclosure at 10⁻¹¹⁰, and the premise `FreqEncloses` of `checkTorusCertificateSharp_sound` is then a
  small norm_num lemma, as for the lunar box.

## 2. P1: the generator

`scripts/sjs/lg00/`, untrusted Python. Every number emitted is exact.

1. **`lg00_chart.py`: the exact chart and the `HamExpr`.**
   - **Normal modes.** η = QY, ξ = Q⁻ᵀX with Q rational: the double-precision normal-mode matrix, whose entries
     are dyadic. This is exactly symplectic for any invertible Q, so H′ = H(11)∘T is an exact rational polynomial
     (69 monomials). Its quadratic part is diagonal up to 10⁻²⁰.
   - **Action–angle variables.** LG00's (14) gives the exact table of 69 terms C_{m,k}(2I₁)^{m₁/2}(2I₂)^{m₂/2}cos(k·φ).
     The sine parts cancel exactly, which the script checks.
   - **The scaled chart.** φ = 2πθ, I = I_c + ℓa, time scale c = 2πκ, so h̃ = (κ/ℓ)·h has no π anywhere. The
     parameters are κ = 160000, ℓ = 3/1000 and I_c = (s₁², s₂²) with s = (253/10000, 91141/5000000), rational
     squares near the torus's mean actions.
   - **The square root.** √(2I₁)√(2I₂) = 2s₁s₂√(1+x₁)√(1+x₂), with x_j = ℓa_j/s_j², is rational up to the two
     square roots. A collects the terms with even m and B those with odd m, divided by √(4I₁I₂). Two forms:
     - **sqrt (default):** h̃(θ, a) = (κ/ℓ)·[A(θ, a) + 2s₁s₂ `sqrt`(1+x₁)`sqrt`(1+x₂)·B(θ, a)], exactly
       (κ/ℓ)·H(11)∘Ψ (§5). The `HamExpr` uses `const`, `action`, `cosMode`, `add`, `mul`, `pow` and `sqrt`.
     - **taylor (option):** the two roots are replaced by their degree-19 Taylor polynomials T₁₉,
       h_K(θ, a) = (κ/ℓ)·[A(θ, a) + 2s₁s₂ T₁₉(x₁)T₁₉(x₂)·B(θ, a)], without `sqrt`.
   - **The Taylor form's remainder bound** (`Chart.remainder_bound`, exact rationals except one exp bound): |√(1+x) − T_K(x)| ≤
     |binom(1/2, K+1)| x^{K+1}/(1−x) for complex |x| ≤ x_max, times the majorant of B on the certificate's domain.
     On the dry run's domain (ρ_H = 0.0076, action radii 0.0106 and 0.0121, x_max = 0.109) it is
     **|h̃ − h̃_K| ≤ 1.40·10⁻²²**, in the scaled units where h̃ ≈ −9.06 on the torus: **1.5·10⁻²³ relative**. The
     factor |√(1+x) − T₁₉(x)| alone is ≤ 4.6·10⁻²⁴.
2. **`lg00_hptorus.py`: the multiprecision torus of h̃ or of h_K** (each form needs its own torus: they differ by
   the remainder, far above the certificate's error).
   - **Method.** A mixed-precision Newton iteration on a 256 × 256 grid, starting from the double-precision torus.
     The residual X_h(K) − ∂_ω K is computed in 520-bit fixed point (`scripts/spin_orbit/hpfft.py`, read-only;
     e^{iu} by mpmath; √((2I₁)(2I₂)) by an exact integer square root in the sqrt form). Corrections come from the
     double-precision Haro–Luque frame.
   - **Exact frequency.** ω = ω₂(r′, 1) is computed at 520 bits from r′ = (A + √5)/D.
   - **Two clean-ups:**
     - **Double-precision noise is never injected.** Starting coefficients below 10⁻¹⁷ of their maximum and
       correction coefficients below 10⁻¹⁵ of theirs are dropped. Without this, rounding noise at 10⁻³⁴ fills the
       whole spectrum and, through the strip weight e^{2πρ|k|₁}, enters the kept set beyond L ≈ 29.
     - **Exact reversibility.** h is even in φ (only cosines), so the zero-average torus has u odd and v even. The
       coefficients are projected exactly onto that subspace after every step. Without this projection, 10⁻¹⁸
       symmetry-breaking noise gives the character witnesses complex coefficients, and the landed packed products
       then lose all cancellation (§4).
   - **Result** (N = 256 and N = 512, ω = (−1.45673214578104424…·10⁻⁴, −2.5923437515169406·10⁻⁴)): the residual
     goes 1.5·10⁻¹⁷ → 1.2·10⁻³⁰ → 2.2·10⁻⁴³ → 1.9·10⁻⁵⁴ → 8·10⁻⁶⁰ rad/yr. The last value is the 520-bit floor:
     3·10⁻⁵⁶ relative to |ω|. ⟨h_K(K)⟩ = −1.69867157646070233·10⁻⁷, inside LG00's (52). The run takes 35 s per step
     at N = 256 and 150 s at N = 512.
   - **The torus of h̃** (sqrt form) starts from that of h_K (warm start). Its residual for h̃ is 1.8·10⁻²⁷, the
     remainder's gradient, and three steps reach the floor at both N: 1.8·10⁻²⁷ → 5·10⁻⁴¹ → 5·10⁻⁵⁵ (N = 256) or
     1·10⁻⁵⁴ (N = 512) → 7·10⁻⁶⁰. ⟨h̃(K)⟩ agrees with ⟨h_K(K)⟩ to all 18 printed digits.
3. **`lg00_gen.py`: the certificate fields and the dry run**, as the Python objects of the SO track's mirror of
   the landed checker (`scripts/spin_orbit/sofx_*.py`, imported read-only).

   | Field | Content |
   |---|---|
   | `ham` | h̃ (default) or h_K above; its jet comes from `adv_jet.py`, the mirror of the landed compiler, plus the `sqrt` node of `lg00_sqrtmirror.py` (7 816 slots for h̃, 8 588 for h_K) |
   | `emb` | angles θ + u/2π (`angleDeg` −1) and actions (I₀ − I_c + v)/ℓ (`actionDeg` 0), at `CertFixed 192`, truncated to the kept set {k : max over components of \|c_k\| e^{2πρ\|k\|₁} ≥ 10^{−L} × the largest} |
   | `wit.charWit` | one character witness E_k = exp(i k·u) per ± pair of the jet's 24 modes, computed from the embedding's own truncated u at 520 bits and truncated at L + 6 digits (L + 2 in the first Taylor runs); `pinHalvings` 8, `pinOrder` 60 |
   | `wit.sqrtWit`, `wit.invWit` | sqrt form only: W_j ≈ √(1 + x_j) along the embedding, keyed by the slot of the j-th `sqrt` (2745 and 2772), anchor 1, margin sup\|W_j − 1\| × 1.1 (rounded up); Q_j ≈ 1/W_j for the node's `inv`; exact integer roots and quotients at 520 bits, truncated at L + 6 digits |
   | `gramInv` | (DK̃ᵀDK̃)⁻¹ from double precision at 48 bits |
   | `torsInv` | the inverse of the mirror's own averaged extended torsion, at 40 bits (as SO-DATA-1) |
   | `freqBox` | as in §1 |
   | `centre`, `radius`, `weightH` | from the embedding's measured action deviations and ι |
   | `params` | M, σ_K, σ_B and σ_T from the measured check quantities × 1.001 (three significant digits, rounded up), err from the invariance rows and the energy, E₀ the measured energy, disp the minimal value of the sharp test |
   | `cfgFull`, `cfgLow` | cutoffs on \|k\|₁; packed advice generated from the exact products (`sofx_packed.PackedEngine`, landed route) |

   **The dry run.**
   - It runs `checkStatic`, `checkHamBounds`, `checkEmbedding`, `checkGram` and `checkTorsion` through the mirror
     (`sofx_check`). `checkInvariance` and `checkEnergy` use the mirror's own bodies on one shared `cfgFull` compose:
     `Slp.compose` is deterministic, so this equals two calls.
   - `sharpTest` is `lg00_sharp.py`, an exact transcription of `ConstantsQ.lean` and `cRRQ`. It reproduces
     `thresholds.sharp` exactly (log₁₀ T = −31.0494 at the scout's point).
   - Everything is exact fixed-point or rational arithmetic, with no kernel.

## 3. The dry run: margins

**Setup.**
- Strip ρ = 29/5000, μ = 10⁻⁵, κ = 160000, ℓ = 3/1000, `CertFixed 192`.
- Witnesses at L + 2 digits in the L = 8 and L = 18 runs, and the same in the L = 36 run started before the finding
  below. The generator's default is now L + 6.
- Cutoffs (`cfgFull` / `cfgLow`, on |k|₁): 25 / 15 at L = 8, 48 / 24 at L = 18, 140 / 30 at L = 36 (kept set capped
  at |k|₁ ≤ 130 there).
- Each run takes its parameters from its own measurements: M = 4800, σ_K = 131/100, σ_B = 73/50, σ_T = 21/100,
  γ = (9/40)|κω₂|/s = 9.33, ν = 8217/2·10⁸.
- **The sharp threshold** on these data is **1.321·10⁻³² (10^−31.88)**, the same in every run. The scout's oracle
  predicted 10^−31.1.

| Sub-check | L = 8 (111 coefficients) | L = 18 (551 coefficients) | L = 36 (2 279 coefficients) |
|---|---|---|---|
| `checkStatic` | pass (ray margin 3.9·10⁻⁷, weight margins 2·10⁻³¹ and 1·10⁻³⁰) | pass (same) | ⟨36a⟩ |
| `checkHamBounds` | pass: bounds 81.8, 49.0, 238, 4791, 533 against M = 4800 (margin 9.4) | pass (same) | ⟨36b⟩ |
| `checkEmbedding` | pass: DK rows 1.07, 1.31, 0.14, 0.16 against σ_K − μ = 1.30999; ι margin 2.1·10⁻⁵ | pass (same) | ⟨36c⟩ |
| `checkInvariance` | pass: rows 4.1·10⁻⁷, 2.1·10⁻⁶, 3.7·10⁻⁷, 6.1·10⁻⁷ against err = 2.13·10⁻⁶ | pass: rows up to 2.574·10⁻¹⁴, err = 2.58·10⁻¹⁴ | ⟨36d⟩ |
| `checkEnergy` | pass: 4.2·10⁻⁸ (E₀ = −9.0595817411237…) | pass: 1.3·10⁻¹⁵ | ⟨36e⟩ |
| `checkGram` | pass: δ = 1.4·10⁻⁶, b = 1.45; margin 6.9·10⁻³ | pass: δ = 6·10⁻¹¹; margin 6.9·10⁻³ | ⟨36f⟩ |
| `checkTorsion` | pass: ‖S‖ = 0.209, δ_T = 1.4·10⁻³; margin 1.0·10⁻³ | pass: δ_T = 6.7·10⁻⁴; margin 1.2·10⁻³ | ⟨36g⟩ |
| `sharpTest` | fails: C₁ err/(γ⁴ρ⁴) = 1.6·10²⁶ (err ≫ threshold, as expected) | fails: ratio 2.0·10¹⁸ | ⟨36h⟩ |
| Python time | 5 min | 18 min (the `cfgFull` compose alone 642 s) | ⟨36i⟩ |

**Where err comes from, and the digits L really needed.** Splitting the invariance rows at L = 12 into the
polynomial residual and the certified radius (`errsplit`, same data):

| | Witnesses at L + 2 | Witnesses at L + 6 |
|---|---|---|
| Rows (total) | 3.8·10⁻¹⁰ | 2.61·10⁻¹⁰ |
| Polynomial residual part | 2.60·10⁻¹⁰ | 2.61·10⁻¹⁰ |
| Certified radius part | 1.2·10⁻¹⁰ | 1.1·10⁻¹³ |
| Largest char-witness radius | 1.1·10⁻¹⁰ | 6·10⁻¹⁴ |

With L + 6 the rows are the genuine truncation error of the torus. That error, computed independently in 520-bit
arithmetic (the residual of the truncated torus for h_K, strip-weighted ℓ¹, in the mirror's units), is:

| L | Coefficients | err |
|---:|---:|---:|
| 8 | 110 | 1.6·10⁻⁶ |
| 12 | 250 | 2.6·10⁻¹⁰ |
| 18 | 550 | 7·10⁻¹⁶ |
| 24 | 986 | 1.4·10⁻²¹ |
| 30 | 1 556 | 1.9·10⁻²⁷ |
| **36** | **2 306** | **2.7·10⁻³³** |
| 40 | 2 840 | 3.3·10⁻³⁷ |
| 44 | 3 430 | 4.4·10⁻⁴¹ |

That is about 0.95 orders per digit. So **L = 36 clears the sharp threshold 1.32·10⁻³² by 0.69 orders**, provided
the witnesses are at L + 6. At L + 2 their radii (about 10^{−(L+2)+4}) still pass at L = 36, but with less room.
The L = 18 run's 2.6·10⁻¹⁴ was mostly witness radius: its own truncation error is 7·10⁻¹⁶.

⟨36final⟩

## 4. Observations for the certifier and for P4

1. **The landed packed product does not merge its four real parts.**
   - `CertPoly.mulPacked` (`KAM/Certificate/Poly/MulPacked.lean:409`) returns `⟨tRR ++ tII ++ tRI ++ tIR⟩`, and the
     mirror does the same.
   - When both factors have real and imaginary coefficients, one key occurs several times in the product. The
     sorted merges downstream (for example `expResidualUp`'s merge of ∂_jE with ∂_jg·E) then cannot cancel, and the
     bounds become loose.
   - **This is sound, but useless in practice.** With LG00 data carrying 10⁻¹⁸ symmetry-breaking noise, every
     character witness got a certified radius of 1–100 instead of 10⁻⁷, and every check failed.
   - The lunar data never hit it: its witnesses are real (its v is odd).
   - **The cure here is exact reversibility of the data:** u odd, so E_k = e^{ik·u} has real coefficients and only
     one real part of each product is non-empty.
   - A checker-side merge (sort and combine the four parts) would remove the hazard for non-reversible clients.
     That is an SO-owned change, for the SO track.
2. **Cost of the whole-program compose.** The jet has 8 588 slots, and `Slp.compose` evaluates all of them, with
   852 genuine products at `cfgFull`. The Python mirror's
   packed route grows about quadratically with the support: 119 s at 111 coefficients, 642 s at 551, and ⟨36i⟩ at
   2 279. A dry run at L = 36 is therefore an overnight job in Python; the kernel route is the D34 one.
3. **Size of the exact data.** The table coefficients C_{m,k} have denominators of up to 303 digits: LG00's decimals
   times the dyadic entries of Q to the sixth power. The exact ball arithmetic of `checkHamBounds` is still instant
   in Python (0.1 s), but the kernel will carry these numbers. Rounding Q to short dyadics (2⁻³⁰) keeps it exactly
   symplectic and shrinks them; I recommend it for P4.
4. **Numerics of the multiprecision torus.** Two clean-ups were essential, and both are in `lg00_hptorus.py`:
   - **Exact reversibility projection.** Without it the mixed-precision Newton converges only linearly (a factor of
     about 250 per step). With it, it converges quadratically to the 520-bit floor: 10⁻¹⁷ → 10⁻³⁰ → 10⁻⁴³ → 10⁻⁵⁷ →
     8·10⁻⁶⁰.
   - **A noise-free start.** Coefficients of the double-precision start below 10⁻¹⁴ of their maximum are dropped and
     rebuilt by Newton. Otherwise 2⁻⁶¹-sized quantization artifacts from the start survive at hundreds of modes.
   - **A residual numerical floor along the near-resonant direction.**
     - The N = 256 and N = 512 tori both converge to the 520-bit floor (8·10⁻⁶⁰). Yet at the modes j·(16, −9) and
       nearby with |k|₁ ≥ 50 they disagree at the 10⁻³⁴–10⁻³⁵ level in u: for example 1.2·10⁻³³ against 3.6·10⁻³⁵ at
       (32, −18). The N = 512 values are flat at about 4·10⁻³⁵ along that direction.
     - The likely cause is aliasing from the high-degree nonlinearity on the coarser grid (degree-19 Taylor chains
       times degree-6 trigonometric terms). An N = 1024 run to settle it was stopped at 9 GB under the new memory
       rule.
     - **Effect.** With the strip weight, these values (and cut-edge values) enter the kept set beyond L ≈ 30, so the
       L = 36 dry run caps the kept set at |k|₁ ≤ 130.
     - **Why the certificate is unaffected in soundness.** The checker measures the invariance error of whatever
       torus is emitted, so a wrong value can only raise err. The truncation-error table of §3 (N = 256 data,
       artifacts included) shows that it does not at L = 36.

## 5. What the certified statement would say

The orchestrator reported during this package that the `sqrt` node had already landed (LOCK-SQRT, D45:
`KAM/Certificate/Expr/{Sqrt,BallSqrt,DiffCalculusSqrt,DiffNodeSqrt}.lean`, `Model/SqrtWitness.lean`, the `.sqrt`
steps of `Ball.lean` and `Compose.lean`; on `main` and on `sharp-v2`, not on this branch's base ab5a54e9). The
generator therefore emits the **sqrt form by default**; the Taylor form remains as an option (`Chart(form="taylor")`).

**The sqrt form (default).** The `HamExpr` is

  h̃(θ, a) = (κ/ℓ)·[A(θ, a) + 2s₁s₂·`sqrt`(1 + x₁)·`sqrt`(1 + x₂)·B(θ, a)],  x_j = ℓa_j/s_j²,

with A and B as in §2: `const`, `action`, `cosMode`, `add`, `mul`, `pow` and two `sqrt`s. It is the Taylor form with
T₁₉(x_j) replaced by the exact root, and 2s₁s₂√(1+x₁)√(1+x₂) = √(2I₁)√(2I₂) because 2I_j = 2s_j²(1 + x_j).
- **It is (κ/ℓ)·H(11)∘Ψ exactly** on the certificate's domain D. Ψ is the explicit canonical chart (θ, a) ↦ (ξ, η) =
  (Q⁻ᵀX, QY), with X_j = √(2(I_c,j + ℓa_j)) cos 2πθ_j and Y_j likewise with sin.
  - Every odd-m term of the action–angle table carries √(2I₁)√(2I₂): the total degree of H(11) is even, so m₁ and
    m₂ are both odd or both even.
  - `sqrtE` is the principal root. On D the ball pass certifies Re(1 + x_j) > 0 (in fact |x_j| ≤ 0.11), so
    `sqrtE`(1 + x_j) is the principal √(1 + x_j) and s_j√2·√(1 + x_j) is the principal √(2I_j).
  - The identity c.ham.eval = (κ/ℓ)·H(11)∘Ψ on D is a finite algebraic identity (69 monomials). Its Lean proof is
    part of the transport P6; nothing numerical enters it.
- **No new premise.** The sharp soundness theorem `checkTorusCertificateSharp_sound`
  (`KAM/CertificateSharp/Sound.lean`) is generic in the `HamExpr`. Its analyticity premise
  `c.ham.NonvanishingOn c.D` comes from the ball pass (`HamExpr.nonvanishingOn_of_balls`), whose `sqrt` case is the
  positivity of the operand. The `sqrt` slot's composition is certified by its witness (`sqrtWitness_sound`).
- **The statement.** Suppose `checkTorusCertificateSharp c = true` holds in the kernel, with
  `hω : FreqEncloses 2 c.freqBox ω*` and `hdio` from `isDiophantine_smul_rP`. Then `CertifiedTorus c ω*` holds: there
  are K∞ and s∞ ∈ (1, 2) such that
  - K∞ is analytic on the strip T_{ρ∞}, primary, and real on real angles;
  - it is invariant for the flow of **h̃ = (κ/ℓ)·H(11)∘Ψ** with frequency s∞ω*, where ω* = (κ/s)ω₂(r′, 1), r′ is
    LG00's noble ratio of Γ′, and s∞ lies within disp of s;
  - h̃(K∞(θ)) = E₀ (the certificate's level; it approximates, and does not equal, the energy of LG00's initial
    data in the scaled chart);
  - K∞ lies within disp of the emitted torus, with the ball and DK bounds of `CertifiedTorus`.
- **The honest claim** is then: "a formally verified KAM torus of LG00's secular Sun–Jupiter–Saturn Hamiltonian (11),
  in an explicit canonical chart, of the Γ′ frequency family on the certified level E₀". (AUDIT-LG00-PROOF-1 F1:
  E₀ only approximates the energy of the Jupiter–Saturn initial data; matching the Table 3 energy, i.e. the
  confinement theorem's T′, is open, LG00-T2.) The remaining gap to LG00's own coordinates is only the transport Ψ∘K∞, with the frequency rescaled by the
  time scale (P6, about 0.2–0.4k lines), and it is exact.
- **What changes in the data** (measured, §3):
  - the jet has 7 816 slots instead of 8 588: each Taylor chain of degree 19 becomes a `sqrt` node of five
    operations (`sqrt`, `inv`, w², w³, w⁵);
  - four new witnesses: for each root, the square-root witness W_j ≈ √(1 + x_j) along the torus, keyed by its slot,
    with anchor 1 and margin sup|W_j − 1| × 1.1, and the reciprocal witness Q_j ≈ 1/W_j of the node's `inv`;
  - the torus is that of h̃ itself (`lg00_hptorus.py`, sqrt form, exact integer square roots in 520-bit fixed point).
    It differs from the Taylor torus by about 10⁻²² relative, and the Newton step from it converges to the 520-bit
    floor in three steps: 1.8·10⁻²⁷ → 5·10⁻⁴¹ → 5·10⁻⁵⁵ → 7·10⁻⁶⁰;
  - **the derivative bounds of `checkHamBounds` grow**, because `ballSqrt` returns the radius R/s ≈ r/s, twice
    the true radius of √ near the anchor, and the w⁵ of the third derivative compounds it. On the dry run's domain
    (the third-derivative row sum dominates M; thresholds on the L = 18 run's other parameters):

    | Form of √(2I₁)√(2I₂) | Jet slots | Largest bound | M | Sharp threshold |
    |---|---:|---:|---:|---:|
    | Taylor T₁₉(x₁)T₁₉(x₂) (option) | 8 588 | 4 791 | 4 800 | 10^−31.88 |
    | **2s₁s₂ √(1+x₁) √(1+x₂) (default)** | **7 816** | **5 157** | **5 170** | **10^−32.04** |
    | √((2I₁)(2I₂)), one root | 7 875 | 6 115 | 6 130 | 10^−32.41 |

    One root of the product puts both factors' spread (x₁ + x₂ ≈ 0.165) into one ball; two roots keep them apart.
    The exact form costs 0.16 orders of threshold against the Taylor form;
- **The mirror.** The SO Python mirror has no `sqrt`. `lg00_sqrtmirror.py` adds it in-process by wrapping three
  mirror functions, without editing them:
  - the jet node, transcribed from `DiffNodeSqrt.lean`; it agrees op for op with sharp-v2's
    `scripts/spin_orbit/lock_jet.py` (itself checked against a Lean-printed jet) on the LG00 expression: 7 816 slots,
    identical program and derivative tables;
  - `ballSqrt` (without `ballRound`, like the mirror's other ball steps); the five bounds of `checkHamBounds` agree
    with sharp-v2's floating-point `scripts/spin_orbit/lock_balls.py` to 10⁻⁷ relative in both forms (5156.47 and
    4790.57);
  - the `.sqrt` compose step with `sqrtWitnessRadius`.

  On the toy expressions of `KAM/Certificate/Tests/Sqrt.lean` it reproduces the Lean outcomes: √I passes
  `checkHamBounds` at M = 2 and fails at M = 1/4; ½√(I⁴) passes at M = 1000 (bound 805); the balls fail closed when
  the domain contains I = 0.

**The Taylor form (option).** The `HamExpr` is the polynomial h_K of §2, and the same theorem holds for h_K. On D,
h_K differs from h̃ by at most the remainder bound of §2: about 10⁻²² relative, against T ≈ 10⁻³¹. **So it does not
give a torus of (11) itself**: a second a-posteriori argument would need h̃'s hypotheses (the analyticity domain and
the five derivative bounds) proved in Lean by hand. The claim would be "a formally verified KAM torus of a degree-19
Taylor model of LG00's Hamiltonian, within 10⁻²² of it on the domain". With the `sqrt` node there is no reason to use
this form, except as a cross-check: the two forms share everything except the factor √((2I₁)(2I₂)).

## 6. What L = 18 under route A would need

Route A (`iso_g1_v2A`; its certifier is SHARP2-C6, not landed) needs L ≈ 16–18 on this torus (scout §3).
- **The data at L = 18 already exist.** The multiprecision torus is far more accurate than needed: two steps
  (10⁻³⁰) would suffice, and N = 256 is plenty because the kept set has |k|₁ ≤ 36.
- **The generator emits them unchanged:** 551 coefficients (275 half keys per component) and 24 witnesses of
  443–700 terms.
- **The dry run at L = 18** (§3) passes all seven landed sub-checks, with err = 2.58·10⁻¹⁴ in the scaled chart:
  10^−13.59.
- **Against route A.** The scout's route-A thresholds are 10^−13.3 (fixed) and 10^−13.9 (iso) with classical
  constants, and 10^−12.2 (iso) with frequency-specific ones. 10^−13.59 already clears the frequency-specific iso
  threshold by 1.4 orders. Against the classical iso threshold, one or two more digits (L ≈ 20) are needed. These
  thresholds come from the scout's oracle, not the checker's own data; the route-A smallness test must be rerun with
  SHARP2-C6's mirror on the measured M, σ's and err.
- **Extra data route A needs.** The refined objects (|Lᵀ|, |N|, |Nᵀ|, sup|T| and the split derivative bounds) are
  computable from the same data, but SHARP2-C6 defines how the certificate carries them.
- **Cost.** At L = 18 the Python compose takes 642 s for 852 products; the kernel cost scales the same way, about
  5× cheaper than at L = 36.

## 7. Reproduction

```
python3 -I scripts/sjs/lg00/lg00_cf.py --json scripts/sjs/lg00/results/lg00_cf.json       # P2 data
nice -n 5 lake build KAM.Planetary.LG00.Frequency                                       # P2 (Lean)
python3 -I scripts/sjs/lg00/lg00_chart.py                                                # exact chart, HamExpr
python3 -I scripts/sjs/lg00/lg00_hptorus.py 256 10 taylor                                # torus of h_K (6 min)
python3 -I scripts/sjs/lg00/lg00_hptorus.py 256 4 sqrt scripts/sjs/lg00/results/lg00_hptorus_N256.pkl
                                                                 # torus of h~, warm start (4 min); N = 512: 15 min
python3 -I scripts/sjs/lg00/lg00_gen.py scripts/sjs/lg00/results/lg00_hptorus_sqrt_N256.pkl L RHO MU CUTFULL CUTLOW [KCAP]
                     # dry run of the pickle's form: results/lg00_dryrun_sqrt_L<L>.json (Taylor: lg00_dryrun_L<L>.json)
```

The runs of §3: `L = 8`: `58/10000 1/100000 25 15`; `L = 18`: `… 48 24`; `L = 36`: `… 90 30 90` on the N = 512
torus. The sqrt-form torus can also start cold (`lg00_hptorus.py N steps sqrt`); the warm start saves the first two
steps.
