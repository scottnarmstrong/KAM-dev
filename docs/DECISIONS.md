# Decisions

Owner rulings are marked *(Scott)*. Orchestrator decisions are revisable unless the owner has ruled on them.

- **D1 (2026-10-27) Headline.** The positive-measure KAM theorem for nearly-integrable real-analytic Hamiltonians
  H = h(I) + f(θ, I) on Tⁿ × B with general Kolmogorov-nondegenerate h. *(Scott: "Let's go for the positive-measure
  theorem for general Hamiltonians!")*
- **D2 (2026-10-27) Route and framework.** *(Scott: "go with your recommendations")*
  - A-posteriori KAM at fixed frequency in the parameterization-method form (no action-angle changes of
    variables, no generating functions, no inverses of diffeomorphisms): primary source HL19 Thm 3.1 with d = n,
    cross-checked against GJLV05.
  - One invariant torus per Diophantine frequency from the unperturbed torus; measure of the union through
    Lipschitz dependence on the frequency (source being pinned).
  - Internal norms: weighted ℓ¹ Fourier(–Taylor) coefficient norms; real-analytic hypotheses converted once.
  - Flows, not maps. Coordinates: angles in ℝⁿ with ℤⁿ-periodicity, actions in an open subset of ℝⁿ; no manifolds.
  - The mechanical-systems theorem (Chierchia's KAM Lectures, Thm 6) is not a milestone; it stays a reference.
- **D3 (2026-10-27) Independence.** Independent development; `arnold1963-kam` and PlasmaLean are references, not
  dependencies. *(Scott, by accepting the recommendation)*
- **D4 (2026-10-27) Toolchain.** `leanprover/lean4:v4.35.0` with Mathlib `v4.35.0`. Palomar's
  `PalomarSubmission/toolchains.json` requires at least `v4.35.0-rc2`.
- **D5 (2026-10-27) Workflow.** Frozen-anchor workflow (skills `lean-project-architecture`, `lean-orchestrator`):
  statements frozen before proofs, one declaration per frozen file, providers below anchors, sealing by
  `by exact`, independent audits; Lean module system everywhere.
- **D6 (2026-10-27) HQ and errata.** The README is the campaign HQ, regenerated at least every 20 minutes and
  after every commit; an errata and deviations ledger is kept for every source we formalize. *(Scott)*
- **D8 (2026-10-27) Route verdict for the measure layer** (orchestrator; revisable). Rate ε^{1/4}, with
  γ ~ ε^{1/4}. Local uniqueness for flows is proved by us, adapting GJLV05 Thm 2 (§6, §8); no source states it.
  Lipschitz dependence on the frequency comes from re-applying the a-posteriori theorem (CCdlL13, Cor. 29–30); the
  defect is O(ε/γ⁴). The measure step uses a McShane extension and a lipeomorphism (Pos01, Prop. 1–2, App. B;
  BC17, §6.5–6.6). Details in `docs/PLAN.md`, "Route verdict".
- **D7 (2026-10-27) Hosting.** GitHub repository `scottnarmstrong/KAM-dev`, created private (*Scott: "commit and push"*)
  and made public the same day (*Scott: "can you make the dev repo public?"*). Source PDFs stay out of git.
- **D9 (2026-10-27) Statement rulings Q1–Q5.** *(Scott: "go with your recommendations on Q1–Q5")*
  - Q1: the headline carries the rate meas(complement) ≤ C·ε^{1/4}; the qualitative (1 − κ) form, with no
    boundary condition, is a corollary.
  - Q2: angle period 1 (Tⁿ = ℝⁿ/ℤⁿ).
  - Q3: each torus is invariant and carries the linear flow with a Diophantine frequency; it is Lagrangian, a
    real-analytic embedding, and close to the unperturbed torus.
  - Q4: gates: the fixed-frequency a-posteriori theorem (HL19 Thm 3.1, d = n), local uniqueness for flows (ours),
    and the measure of the Diophantine set (Pos01 §1d).
  - Q5: n ≥ 2; B bounded, with a regular boundary for the rate form; ∇h bi-Lipschitz on B̄; h + f real-analytic
    on a uniform complex neighbourhood of Tⁿ × B̄.
- **D10 (2026-10-27) Public ledger.** The errata and deviations ledger stays public, CANDIDATE entries included;
  each is labelled unverified until checked against the pinned PDF. *(Scott: "keep the ledger public, it's fine")*
- **D11 (2026-10-27) Statements approved and frozen.** *(Scott: "approve all", on the review page of statement draft
  v0.2, claude.ai/artifact/WP8cHuhjvWTSSMkubhU8f2)* The approval covers the three decisions on that page: the
  inner boundary-layer reading of "regular boundary"; G1's uniform constants with margin μ and bound γ̄
  (ledger D-G1-1); and G1's explicit conclusion margins. Frozen: 5 theorem anchors (`KAM/Frozen/Theorems/`,
  `DRAFT_SORRY`) and 20 definitions (`KAM/Frozen/Defs/`, sealed whole files), byte-identical to the approved text,
  hashed in `manifest/frozen-anchors.json` (file, prefix/suffix and elaborated ABI hashes). Providers:
  `KAM/Provider/<Name>.lean`, quarantined until sealing. Draft and audit evidence, including the Lean refutation of
  draft G1 v0.1, archived at `/mnt/HC_Volume_106379410/kam-evidence/2026-10-27-statements-v0.2/`.
- **D12 (2026-10-27) Working norms** (orchestrator; refines D2). The frozen G1 hypotheses are sup-norm bounds of a
  Hamiltonian on an arbitrary open domain, so G1, G2 and the measure layer are proved in sup norms on complex
  domains, as in HL19 and GJLV05. Products and compositions are then immediate, and Cauchy estimates are
  one-variable. Weighted coefficient norms enter only through the cohomological equation and Fourier-coefficient
  arguments, joined to sup norms by the strip bridge (blueprint Part 1).
  - The cruder small-divisor exponent τ + n replaces Rüssmann's τ. This is harmless: G1's constants may depend
    on ρ, and only the γ-dependence matters downstream.
- **D13 (2026-10-27) Phase 1 and packages.** *(Scott: "start Phase 1, and coordinate Zohar's work as packages.
  Just fix his code if you don't like it")*
  - Phase 1 runs as in `docs/PHASE1.md`: blueprint parts p0–p4, then the dependency graph.
  - Collaborators pick work from `docs/campaign/PACKAGES.md`.
  - The orchestrator may change collaborators' code directly; it reviews and fixes such code as it lands.
- **D14 (2026-10-27) Parallel tracks.** *(Scott: "Let's incorporate all this planetary stuff into the plan. Let's
  formalize all of it! It's ok if it is on parallel tracks.")* Four tracks (`docs/TRACKS.md`):
  - K: positive-measure KAM;
  - I: isoenergetic KAM, two-degree-of-freedom confinement, the restricted three-body problem;
  - N: Nekhoroshev (quasi-convex, then steep);
  - P: planetary (properly degenerate KAM, planar two-planet problem, the fixed-Sun n-planet variant, the spatial
    theorem later).

  Each track runs the full pipeline, with its own owner approval of exact Lean statements before freezing.
- **D15 (2026-10-27) Authors.** The repository's authors are Scott Armstrong and Zohar Komargodski (GitHub
  zkomargo). *(Scott)*
- **D16 (2026-10-27) Author headers of the frozen files.** *(Scott: "yes change the frozen file authors too")*
  - The copyright and `Authors:` lines of the 25 frozen files (and of the provider stubs) now name Scott Armstrong
    and Zohar Komargodski.
  - This is a hash move that does not change meaning. Every byte after the header comment is unchanged (checked
    file by file), and all 25 elaborated ABI hashes are identical before and after.
  - Only `full_file_sha256`, `prefix_sha256` and `definition_closure` hashes in `manifest/frozen-anchors.json`
    changed. Log: `docs/MANIFEST-CHANGES.md`.

- **D17 (2026-10-27) Track N dimension.** N-HEAD (quasi-convex Nekhoroshev with exponents 1/(2n)) is stated for
  n ≥ 3 (track N owner question 1). *(Scott: "approve n ≥ 3 for track N")* The other track-N questions wait for the
  statement audit and the review page.
- **D18 (2026-10-27) Track N rulings Q2–Q6.** *(Scott: "approve your other recommendations for track N too")*
  - Q2: pointwise `‖f‖ ≤ ε`, with BM11's constants rescaled by a factor of two, plus a separate size-zero theorem
    (N-ZERO).
  - Q3: constants uniform in both h and f, given (n, R, s, M, m), as BM11's stable constants; no added
    frequency lower bound.
  - Q4: N-HEAD states existence on the whole interval, equality with every other solution, and the margin
    C·ε₀^{1/(2n)} ≤ R/4.
  - Q5: freeze N-QC and N-ZERO as gates; defer N-STEEP and BM11's uniform inverse-radius claim.
  - Q6: the suspected BM11 issues E-N-BM-1..3 are resolved before the proof route is signed off.

  These rulings fix the shape. The exact Lean text still needs the owner's line-by-line approval after the
  statement audit.
- **D19 (2026-10-27) Track I rulings Q1–Q5.** *(Scott: "approve your recommendations for track I too")*
  - Q1: the uniform isoenergetic gate fixes ω*, σ_ω, the endpoint distance ν, γ̄ and the margin μ before
    C₁, C₂, C₃.
  - Q2: dynamics are stated as an exhibited global solution plus agreement with every local solution; no flow is
    defined in advance.
  - Q3: the bordered determinant is nonzero on the real slice of B_{r₀}, after shrinking r₀ if needed.
  - Q4: the first physical region is the prograde interior annulus with e₊ < 1/4 and a₊(1 + e₊) < 1, open in
    phase space and independent of μ.
  - Q5: I-KEPLER is a separate joint determinant/value gate, and the documented ≤ and sign corrections to HL19
    are adopted after independent source review.

  These rulings fix the shape. The exact Lean text still needs the owner's line-by-line approval after the
  statement audit.
- **D20 (2026-10-27) Tracks I, N and P approved and frozen.** *(Scott: "approve track I; approve track N with N-HEAD-C;
  approve track P")*
  - **Track I:** 4 theorem anchors (I-G1 isoenergetic KAM, I-HEAD confinement, I-R3BP, I-KEPLER) and 15
    definitions, in `KAM/Frozen/Iso/`.
  - **Track N:** N-HEAD-C (the complex-Hessian-bound headline), N-ZERO, N-QC and 11 definitions, in
    `KAM/Frozen/Nekhoroshev/`. N-HEAD (real bounds only) is not frozen; it stays a recorded open question (source gap
    F-N1).
  - **Track P:** the exact v0.2 text, which implements the recommendations on Q-P1–Q-P7. That is 3 theorem anchors
    (P-G corrected, P-PLANAR, P-FIXED) and 33 definitions, in `KAM/Frozen/Planetary/`.
  - All 69 declarations are byte-identical to the approved drafts. The manifest now holds 94 anchors.
  - The anchor guard now also accepts `abbrev` for definition anchors, and the `EuclideanSpace` lint ignores
    comments.
  - Drafts and audit scratch are archived at `/mnt/HC_Volume_106379410/kam-evidence/2026-10-27-tracks-INP/`.
- **D21 (2026-10-27) Model policy for the proof campaign.** *(Scott: "for the proof writing campaign you should use
  Sonnet agents and use GPT 6.1 sol (in tmux, yolo mode, not fast mode) as auditors. You can also use a second
  Opus 5.5 suborchestrator in a tmux with its own sonnet if you want")*
  - Proof writers are Sonnet agents.
  - Auditors are Codex GPT-6.1-Sol sessions in tmux, in yolo mode, on the default service tier (not fast mode).
  - Optionally, a second Opus 5.5 sub-orchestrator runs in tmux with its own Sonnet workers.
- **D22 (2026-10-27) Milestones from the collaborator's research question adopted.** *(Scott: "yes, adopt the five
  milestones into tracks N and P")*
  - Track N gains N-PARTIAL-CONVEX (stopped properly-degenerate Nekhoroshev, Nekhoroshev 1977 Thm 4.4) and
    N-AVERAGING (averaging for most initial conditions, Arnold–Kozlov–Neishtadt Thm 6.11).
  - Track P gains P-EXP-SAFE (Nekhoroshev 1977 Thm 12.3 for the planar problem with a moving Sun, with the source's
    exponents), P-AMD-CONFINEMENT (the angular-momentum confinement helper) and P-SECULAR-BOX (the
    Sun–Jupiter–Saturn averaged-model box at the actual masses).
  - Each goes through Phase 0: drafting, independent audit, owner approval of the exact text, then freezing.
- **D23 (2026-10-27) Sub-orchestrator for tracks I, N, P.** *(Scott: "use the Opus suborchestrator for tracks I, N and P")*
  - A second Opus 5.5 orchestrator (account claude-8, tmux `kam-suborch`) runs tracks I, N and P end to end: the D22
    additions, blueprints, dependency graphs and proof campaigns, under the D21 model policy.
  - It works in the worktree `/root/code/KAM-inp` on branch `inp`, and lands through `scripts/land-branch.sh inp`
    (lint and build before every landing).
  - It keeps its own HQ files `docs/campaign/campaign-INP.json` and `docs/campaign/progress-INP.json`, which the README
    generator merges.
  - Owner questions and approvals go through the main orchestrator. The main orchestrator keeps track K and the HQ.
- **D24 (2026-10-27) Codex agents run GPT-6.1-Sol at medium effort.** *(Scott: "can you take down your astra subagents
  to sol-medium please")*
  - No GPT-6-Astra sessions.
  - The seven idle Astra sessions of Phase 0 and the research thread were restarted on GPT-6.1-Sol at medium
    effort, resuming their conversations.
  - Auditors launched later use medium effort. This refines D21.
- **D25 (2026-10-27) D22 additions approved: track P (all three milestones) and N-PARTIAL-CONVEX.** *(Scott: "approve P
  additions and N-PARTIAL-CONVEX")*
  - **Track P:** the exact v0.4 text of P-AMD-CONFINEMENT (`amdConfinement`), P-EXP-SAFE
    (`planetaryExponentialSafety`) and P-SECULAR-BOX (`secularBoxSafety`, `secularBoxAtCitedMasses`), with 34
    definitions. Source: `.drafts/P/Additions.lean`, sha256 `bf4b9d474e4c3fa32844af887f90851cb5bd026c101f2b5fc882b9169d5e72f0`.
    The recommendations on Q-P-A1–A5 are adopted (all yes).
  - **Track N:** the exact v0.4 text of N-PARTIAL-CONVEX (`partialConvex_nekhoroshev`), with 7 definitions, as in
    `docs/tracks/N/REVIEW-additions.md`. That is the draft sha256
    `ebef5cbca47162d83c5481726408bd4c2977375526c3579d0c791dbd1b80af4d` minus the four deferred averaging declarations.
    The recommendations on questions 1–4 are adopted:
    - the convex proof specialization on the enlarged domain G′;
    - fixed-h complex-bound inputs;
    - N-AVERAGING deferred until its primary source is pinned;
    - E-N-ADD-1 recorded as a candidate erratum, and the specialization as a deviation.
  - Review pages: claude.ai/artifact/7ENmWAuf34EGcwtLyBryPH (P), claude.ai/artifact/4RfC5jjTbqfgGksuQZvk1i (N).
  - The sub-orchestrator freezes them as for D20.
- **D26 (2026-10-27) First seal: G3. Two corrections to the frozen-anchor guard.** *(orchestrator; technical)*
  - **Seal.** `KAM.volume_not_diophantine_le` is SEALED. Its provider is `KAM.Provider.volume_not_diophantine_le`:
    the Sonnet prover for package P-G3, an independent GPT-6.1-Sol medium audit (PASS WITH NOTES), and a
    `leanchecker` kernel replay. Its axioms are `propext`, `Classical.choice` and `Quot.sound` only.
  - **Guard correction 1.** The guard's lexer treated the `'` of Lean's `∑'` as opening a character literal, which
    hid the rest of a file from the guard. It now masks only genuine character literals, matching
    `check_lean_modules.py`.
  - **Guard correction 2.** A frozen theorem whose explicit binders precede the colon cannot be sealed by a bare
    `by exact <export>`. A sealed body may now apply the export to exactly those binder names, all of them, in
    order, and to nothing else.
  - The upstream skill script `check_frozen_anchors.py` has the same two limitations (reported to the owner).
- **D27 (2026-10-27) Lean status `BYPASSED` for route substitutions.** *(orchestrator)*
  - **Meaning.** A graph step is `BYPASSED` when its proved parent's Lean proof follows another valid route, so
    the step's own conclusion is never formalized. Its `LEAN_NOTE` records the route and the audit that confirmed
    no proved consumer needs the step.
  - **Uses so far:**
    - `step:p1:li-cubes` and `step:p1:li-image`: the Mathlib Hausdorff-measure route, which the blueprint itself
      offers (I-LIP audit).
    - `step:p1:han-series`: the contour identification of the coefficients (I-STRIP-5 audits 1–2).
    - I-ZMAP's bypassed steps, to be recorded when it lands.
  - **Positive widths.** Strip widths are positive and `n ≥ 1` wherever a strip occurs. Part 1's conventions now
    state this explicitly.

- **D28 (2026-10-27) N-AVERAGING approved.** *(Scott: "approve N-AVERAGING")*
  - The exact v0.5 text is approved: `HasAveragingFrequencyRank`, `averagingError`, `averaging_mean` and
    `averaging_most`. Source: `.drafts/N/Averaging.lean`, sha256
    `6b8bf1941fd1c30f3d8ca1e81b304873d31959eae85809b52f39c9e6e132ff62`.
  - The text is re-transcribed from AKN06 §6.1.9 (Thm 6.11, Cor. 6.1, p. 243), checked against Nei76, and passed
    the independent audit v0.5.
  - The recommendations on questions 1–4 are adopted:
    - the analytic specialization with fixed-system constants;
    - both forms kept;
    - candidate erratum E-NAVG-NEI-17 (Nei76 (17)) recorded, with the integral-of-maximum repair as a declared
      deviation;
    - the audit-first condition is already satisfied by v0.5.
  - Review page: claude.ai/artifact/2QX93h35t62Fmb49UGamrm.
  - The sub-orchestrator freezes it as for D25.
- **D29 (2026-10-27, 21:00) Overnight mode.** *(Scott: "ok we go into overnight mode, defer approvals and requests and
  go with your best recommendation and i see in the morning. formalize as much of this as you can!" and "please keep
  the agents active and going and get the code written")*
  - Until the owner returns, decisions that normally need the owner are taken by the orchestrators' best
    recommendation.
  - Each such decision is logged in `docs/campaign/OVERNIGHT.md` for morning review.
  - No new statement is frozen: approvals of exact Lean text are deferred to the morning. Source requests wait too.
  - Proof work runs at full throughput.
- **D30 (2026-10-29, 10:40) Lunar spin–orbit certificate project (track SO).** *(Scott: "Let's start now! Let's aim
  for 3.3%! Let's go!")*
  - Start the project of `docs/explorations/lunar-spin-orbit-certificate-proposal.md`, as modified by its feasibility
    report: the target band is |p(t) − 1| ≤ 33/1000 with the proposal's frequencies ν± = 1 ± 1/(40 + g).
  - Deliverables: a reusable certificate checker with a soundness theorem (the "black box" turning numerical KAM
    candidates into Lean theorems through `g1_explicit`), and the lunar barrier and confinement theorems.
  - Plan, refinements and waves: `docs/campaign/design/SPIN-ORBIT-PLAN.md`. Final statements are frozen only after the
    owner approves their exact Lean text.
- **D30 (2026-10-28) Track W (PDE KAM) adopted.** *(Scott: "go with recommendation", answering the owner questions
  in §9 of [`explorations/pde-kam-and-leapfrogging.md`](explorations/pde-kam-and-leapfrogging.md))*
  - New track **W**: two-frequency quasiperiodic solutions of the cubic Dirichlet wave equation
    `u_tt = u_xx − m u − u³` on `[0,π]`, modes `J = {1,2}`, every fixed `m > 0` (Pöschel 1996, CMH 71, Main Theorem).
  - Q1: the real scalar wave equation, not the cheaper cubic NLS route.
  - Q2: density one in the action parameters is the first measure conclusion; nothing is claimed about general
    initial data.
  - Q3: the first headline is analytic existence, two independent frequencies, exact PDE reconstruction and
    smallness. Linear stability and Whitney regularity are later gates.
  - Q4: the blueprint repairs the source normalization once E-PDE-W-1/2 and E-PDE-KP-1 are independently checked.
    The printed, inconsistent formulas are never frozen.
  - Leapfrogging (Hassainia–Hmidi–Masmoudi): GO-LATER. Its first milestone is the four-point-vortex orbit.
  - Stage: source and design (blueprint-W, errata verification, then milestone W0: normalization and the
    cubic-gradient interface). Exact Lean statements follow the normal pipeline, with independent audit and owner
    approval before any freeze. Track W changes no K/I/N/P frozen surface.
  - Lean namespace `KAM.Wave` (provisional).
- **D31 (2026-10-29, 16:10) Graph P definition and convention nodes after all 22 frozen theorems were sealed.** *(Scott,
  answering the four owner questions of P-GRAPH-CLOSE-audit-1, all with the recommended option.)* None affects a sealed
  theorem; they decide how seven graph P nodes close.
  - `bpP:p0:totality`, `bpP:p1:order`: accepted as reviewed conventions, enforced by guard proofs at each consumer; the
    graph records them with a supported non-PROVED representation and this ruling.
  - `bpP:p3:conv#data`, `bpP:p11:sec-conv#data`: the weighted-norm interface (WSummable / HasFiniteWNorm / WBound and a
    real norm totalized off the finite locus) is accepted as faithful.
  - `bpP:p7:conv#data`: accepted as faithful on its domain deDom; the totalized solver value off deDom is not claimed as
    the source map.
  - `bpP:p11:sec-D#data`, `bpP:p11:sec-E#data`: choose-or-default records accepted under their proved local specification
    guards; the missing source objects (the exact shell of sec-D, the complex pullback identifications of sec-E) are
    formalized before these two nodes close (package P-SEC).
  - *(Addendum 2026-10-29, 16:58; Scott, recommended option.)* `bpN:p0:avg-totality` (the averaging remark: attained
    sup, nonempty compact interval, ω_h of class C²) is treated like `bpP:p0:totality`: a reviewed convention recorded as
    ASSUMED, enforced by guard proofs at each consumer (mean_family, Averaging/Mean.lean).
- **D32 (2026-10-29, 17:15) Graph N blueprint scope repair of three Part 1 steps.** *(Scott, recommended option.)*
  N-SYNC-audit-1 (F1, F2) found that `stepN:p1:co-exc`, `stepN:p1:co-time` and the compound `stepN:p1:co-conc` state
  frequency bounds without the hypotheses H1–H5 on h (blueprint-N `p1-interfaces.tex:227-230` binds them only in
  clause (d)); as written they are false (h = 0). The Lean proofs `const_exceptional`, `const_time`, `const_conclusion`
  assume H1–H5 (`HeadHyp`), which the sealed theorems supply. Ruling: a reviewed graph amendment adds H1–H5 to the
  three steps' SOURCE_HYPOTHESES, recorded as a repair of our own blueprint (not a source erratum), with
  N-SYNC-audit-1 as the independent review; the steps are then PROVED by those theorems, and co-conc is split so its
  proved identities count separately. No frozen statement changes.
- **D33 (2026-10-29, 20:45) Release clean-up decisions for the original project.** *(Scott, on CLEANUP-PLAN.)*
  - Renames of the ~1,840 package-prefixed declarations: later (not part of this clean-up).
  - Copyright: one uniform two-author line (and Authors line) in every file; no comment credits one contributor.
  - The blueprints ship, so the `bp*:` labels cited in Lean comments stay.
  - The proof dependency graphs (`docs/graph/*/DEPGRAPH.md`) ship; the built PDFs do not.
- **D34 (2026-10-30, 08:31) Lunar kernel route: fix the packed-product implementation.** *(Scott: "(A)", answering the
  orchestrator's three options after SO-DATA-2's stop.)*
  - One packed shard of the lunar certificates needed more than 13.6 GB of kernel memory at the planned block size;
    only blockRows 4 fits (6.4 GB), projecting 100-170 CPU-hours for both tori, about 50x worse per shard than
    SO-REPLAY2. SO-KPERF located the cost in the landed packing (linear accumulators, quadratic in bits; packing
    alone 4.0 of 7.3 GB per shard), where SO-REPLAY2's prototype used balanced shift trees.
  - Ruling: rewrite the packing inside KAM/Certificate/Poly (balanced or sparse packing), with every signed statement
    unchanged and the packed-product soundness lemmas re-proved and independently audited, then resume SO-DATA-2.
    Rejected for now: paying ~150 CPU-hours (B) and the HL19 fallback (C).
- **D35 (2026-10-30) Track R: Rüssmann's KAM theorem, frozen and sealed.** *(Scott: "Can you also separately start the
  Russman theorem (again on a separate branch)", then "approve R-HEAD with Q1(d), other recommendations", then "once it
  is sealed, merge to main", and "If you think that Russman should be a main result, please update the README".)*
  - New track R (`docs/TRACKS.md`), run as a side campaign on lemma.farm on branch `russmann`, additive only.
  - Ruling R1 (`docs/tracks/R/RULINGS.md`): the strong form Q1(d), `∀ κ > 0, volume (FD \ russmannCover …) ≤ κ · volume FD`;
    `∃ τ > n − 1` chosen before δ, κ and f; `1 ≤ n`; `IsConnected B`; Rüssmann's condition inline; new frozen cover.
  - Frozen anchors `russmann.russmannCover.v1` and `russmann.russmann_kam.v1` (manifest 146). Statement audit
    AUDIT-RUSSMANN-STATEMENT-1, seal audit AUDIT-RUSSMANN-SEAL-1 (one documentation-only finding, recorded in R1),
    kernel replay of the 16 new modules ok. Landed on `main` at 36c47bb8. Listed as main theorem 3 of the README.
- **D36 (2026-10-30) Sharp a-posteriori theorems and the sharp certifier.** *(Scott: "make these improvements in a
  separate branch and then merge to main once they are finished, and do so without messing up the SO work", "I want
  it to be the least crude such theorem in existence", "once you are done with the sharp certifier, we will switch the
  lunar certificate to the sharp certifier".)*
  - Branch `apost-sharp` (side campaign on lemma.farm), landed at dfae4a77; additive only.
  - `KAM.cohomological_parseval`/`_russmann` (exponents τ + n/2 and τ); `KAM.Sharp.g1_sharp`, `KAM.Iso.Sharp.g1_sharp`
    (design `docs/campaign/design/APOST-SHARP-LEAN-DESIGN.md`, blueprints `p2s-sharp`, `p2s-iso-sharp`, two independent
    design audits with corrections applied); `KAM/CertificateSharp` with `checkTorusCertificateSharp_sound`; parameter
    boxes `g1_box`. Kernel replay of the 48 new modules ok.
  - The lunar certificate is to move to the sharp certifier (owner, coordinated with the SO orchestrator).
  - Continuing on later branches: v2 (uniform dominance over published explicit theorems), checker-side sharpness,
    frequency-specific small-divisor constants, applications study.
- **D37 (2026-10-30, 11:45) Lunar band target 2.8–2.9 %, with the sharp certifier.** *(Scott: "There is a MUCH sharper
  certificate theorem now and this should make our lunar SO project much easier, in fact, we can shoot for below 3%
  now I think. Maybe 2.8-2.9%".)*
  - The lunar certificate moves to the sharp certifier `checkTorusCertificateSharp` (D36; same certificate, same
    sub-checks, sharp smallness test; threshold about 1e-25 instead of 1e-75 for R1).
  - Target: barriers at ν± = 1 ± 1/(N+g), g = (√5−1)/2, N ≈ 50 (band about 2.9 %, primary) or 55–60 (about 2.8 %,
    stretch); floor 2.62 % (separatrix), per docs/explorations/lunar-band-2p8-2p9.md. SO-GEN3 computes the tori, a new
    parameter package for the sharp constants, the data sizes and the certified band; the R1 lunar data
    (87 digits, 3.3 %) are superseded. The frozen statements (freeze proposal) will use the new band.
- **D38 (2026-10-30, 12:12) Lunar barriers at N = 65 (band about 2.71 %).** *(Scott: "Why don't we aim for N=65 and see
  how good we can get (we just adjust if we cannot hit this, I suppose)?"; the next certifier version keeps the
  certificate format and is expected within 1–2 hours.)*
  - Barriers at ν± = 1 ± 1/(65+g), g = (√5−1)/2: SO-GEN3's interim study gives a band of 2.713 % (floor 2.62 %),
    about 40 digits and 1–2k terms per torus under the sharp certifier. Fallbacks N = 60 (2.76 %), 55 (2.82 %).
  - Proceed now with the work independent of the certifier's strength (Diophantine lemmas, sharp barrier and
    assembly variants with the band as a parameter, data-emitter reducibility fixes, the full SO-GEN3 study at N = 65);
    the final data generation and kernel passes wait for the next certifier version (same format).
- **D39 (2026-10-30, 13:18) Kernel depth and ball arithmetic: fix the checker.** *(Scott: "(a) Fix the checker",
  answering SO-EMITFIX's two findings.)*
  - Finding 1: the kernel's reduction depth is bounded (default maxRecDepth 512), and the checker's non-tail-recursive
    traversals of CertPoly term lists (foldr/map/sums; the lazy kernel also turns foldl accumulators into deep thunks)
    fail beyond about 2,000-3,000 terms; the lunar polynomials are longer. Finding 2: `Slp.balls` evaluates the
    Hamiltonian's balls in exact ℚ, whose sizes roughly double per multiplication over the 887-op program
    (checkHamBounds above 10 GB at every expOrder tried).
  - Ruling: change the checker's implementation, as in D34: balanced (log-depth) traversals of term lists in the
    model, polynomial and sub-check code, and outward dyadic rounding of the slot balls in `Slp.balls` (with the
    shared operand bound once and the accumulator built without quadratic copying); every signed statement and the
    certificate format unchanged; the soundness lemmas re-proved and independently audited. Rejected: raising
    maxRecDepth for data checks (AGENTS.md rule 4 stays).
- **D40 (2026-10-30, 13:31) Track SO freeze plan: freeze proposal 2 approved.** *(Scott: "Approve all recommendations",
  on docs/tracks/SO/FREEZE-PROPOSAL-2.md, questions Q1-Q11.)*
  - Freeze three theorems (`lunar_spin_confinement`, `lunar_barriers`, `lunarPLo_lt_lunarPHi`) and the ten
    definitions of the proposal (`soEcc`, `soEps`, `soCoeffPoly`, `soA`, `soModes`, `soV`, `soField`,
    `SoBarrier` with the invariance written out, `lunarPLo`, `lunarPHi`); the statements mention only the ODE and
    literals.
  - Literals by the proposal's rules: the band δ by rule B from the final certified data (interim 2.714 %), the window
    by rule W (interim 9933/10000 … 10067/10000), written as fractions (precedent 33/1000).
  - Timing: freeze only after the final N = 65 certificates pass the kernel; the literals computed by the rules are
    recorded with the freeze. A fallback to N = 60 or 55 changes only the literals, which the owner re-approves.
  - Not frozen now: either certifier's soundness theorem (Q4). Before the freeze the landed `SoBarrier` switches to
    the frozen structure (Q11). Narrower window accepted (Q10, D-SOF-4).
- **D41 (2026-10-30, 14:35) Track W statements approved: freeze W-NLW2 and its eleven definitions.** *(Scott: "I approve
  the KAM for a PDE statements".)*
  - Approved text: the twelve declarations of docs/tracks/W/W-STATEMENTS.md, revision 1 (commit ffcbdb93; statement
    audit 2 PASS WITH NOTES): `lam`, `sineMode`, `ellWeight`, `WaveSpace`, `coeff`, `reconU`, `reconV`,
    `cubicGrad`, `linearTorus`, `IsAnalyticTorusEmbedding`, `IsClassicalSolution` and the theorem `nlw2`, with
    the orchestrator rulings Q1–Q5 recorded there (weighted coordinates; positive carriers; total η; AnalyticOnNhd;
    paths KAM/Frozen/Wave/{Defs,Theorems}, namespace KAM.Wave). `nlw2` is frozen with the manifest-bound body
    `by sorry` (DRAFT_SORRY); definitions are frozen whole.
  - Track W is run by its own sub-orchestrator (freeze, identity audit, blueprint W1–W8, dependency graph, proof
    campaign), reporting to the main orchestrator; landings go through kam-inp.
- **D42 (2026-10-30, 14:35) Next: the Moon locked in synchronous rotation (scoping).** *(Scott chose C with A: "Moon
  locked forever".)* Scoping study for librational invariant tori around the synchronous periodic orbit (Celletti
  1994), the route for the Lean statement (certified normal form or a G1 for non-graph tori), and a numerical
  feasibility check; no statement is frozen without owner approval of its exact Lean text.
- **D43 (2026-10-30, 16:00) The generated root is split into parts.** *(Scott: option (b) of "exempt the root from
  the 1500-line rule / split it / leave it".)* `scripts/gen_root_imports.py` writes `KAM.lean`, which imports one
  generated part `KAM.Root.<Area>` per top-level area (an area with more than 1000 modules is split further by
  its next name component), so no generated file reaches the 1500-line cap (the root was 1489 lines). The parts
  count as the root for the provider and DRAFT_SORRY rules; no module other than `KAM.lean` may import a part
  (lint). `hq-update.sh` and `land-branch.sh` regenerate and stage `KAM.lean` and `KAM/Root/` together.
- **D44 (2026-10-30, 16:40) v2 of the sharp a-posteriori theorem and the v2 certifier land (side campaign).**
  Route A of v2 (`KAM.Sharp2.RouteA`, audited AUDIT-ROUTEA-1), the route-B modified step (`modified_stepB`, with the
  cubic tangential error L10; design re-audited AUDIT-SHARP2-FIX-{fixed,iso}-1), the l1 entry foundations, and the v2
  certifier `checkTorusCertificateV2` (route A; soundness audited AUDIT-C6-1 PASS) land at 86089b36, additively. The
  landed sharp certifier is the `Sum.inl ()` route of the v2 engine, so switching cannot lose a passing certificate.
  The dominance claim over Haro–Luque 2019 and corrected Figueras–Haro 2024 is a fair finite parameter study of the
  design (APOST-SHARP-V2.md §12), not yet a property of a proved route-B theorem. Note for the SO orchestrator:
  `docs/campaign/design/SHARP-CERTIFIER-FOR-SO.md` (update section).
- **D45 (2026-10-30, 15:50 UTC) Moon-lock route (follow-up to D42).** *(Scott, answering the six questions of
  docs/tracks/SO/studies/SO-LOCK-SCOPE.md §5.)*
  - **Statement L1:** confinement by a single librational invariant torus (the solid-torus argument via
    `gen_barrier`). No shell between two tori.
  - **Route (a′):** an exact symplectic change to polar coordinates around the synchronous orbit, with the landed
    certifier applied unchanged. The one trusted-engine extension is a new primitive `HamExpr.sqrt`, audited like the
    sharp certifier. No new frozen G1 for non-primary tori.
  - **Target:** N = 65 directly (libration about 74°, |p − 1| ≤ 2.5 %). No N = 40 pilot.
  - **Centre:** the bounds are stated around a **certified synchronous periodic orbit**, not an uncertified rational
    centre c(φ).
  - No Birkhoff normalization.
  - The novelty wording stays conditional on reading Celletti (1994) in full.
  - As always, the exact Lean statements are shown to the owner before any freeze.
- **D46 (2026-10-30, 18:30) Route B lands; heavy kernel tests are opt-in.** Route B of the v2 theorem and the combined
  `KAM.Sharp2.g1_v2` / `KAM.Iso.Sharp2.iso_g1_v2` (best of v1, route A, route B; audits AUDIT-ROUTEB-{fixed,iso}-1 PASS),
  the l1 entry step on route A and L8′ in the v2 certifier land at b9e58666. *(Scott, after lemma.farm's memory guard
  killed a 15 GB, 3-hour test build: "Do NOT rebuild RefinedRefR1 (or other heavy V2 Tests files)"; a guard now kills
  any single lean process above 10 GB.)* Lunar-size `decide +kernel` tests live in `kernel-tests/`, outside the library:
  a plain `lake build` never compiles them; they run only with the owner's approval. Certificate data runs belong in
  opt-in targets or a separate repository for the same reason.
- **D47 (2026-10-31, 07:00 UTC) The N = 65 band literal is 2.755 %; rule B's emitter-tightness clause is relaxed.**
  *(Scott: "accept 2.755%", answering SO-DATA3 audit 1 F1.)*
  - The emitted outer graph bounds of the N = 65 data stay as certified: lower pLo 0.9724531, upper pHi 1.027544.
    They lie about 4.2e-4 from the grid extrema because of the SOS slack on the band edges. Rule B's rounding
    (δ = ⌈10⁵ M⌉ / 10⁵ = 2755/100000, band [0.97245, 1.02755]) and rule W (window 9934/10000 … 10066/10000) are
    applied as written.
  - The clause "within about 10⁻⁶ of the computed extrema" (FREEZE-PROPOSAL-2 §1.4) is waived for this package.
    A sharper SOS enclosure is not pursued now.
- **D48 (2026-10-31, 07:10 UTC) The LOCK-DATA certificate data land as is.** *(Scott: "land the lock data as-is".)*
  About 131 MB in 1,307 files, the largest 0.12 MB, so far below GitHub's 100 MB per-file limit. The 50 MB flag was
  the project's own repo-growth threshold; no shrinking.
- **D49 (2026-10-31, 07:10 UTC) Freeze approvals.** *(Scott: "yes freeze these numbers (band and lock)".)*
  - **Band:** freeze FREEZE-PROPOSAL-2's anchors (D40) with the final literals of D47:
    - `lunar_barriers` with `SoBarrier (97245/100000) (102755/100000)`;
    - `lunar_spin_confinement` with `|p − 1| ≤ 2755/100000`;
    - `lunarPLo = 9934/10000`, `lunarPHi = 10066/10000`;
    - the window lemma and the D40 definitions.
    Then seal through the landed `lunar_barriers_65_v2` / `lunar_spin_confinement_65_v2`.
  - **Lock:** freeze FREEZE-PROPOSAL-LOCK §1 exactly (`IsSyncOrbit`, `lunarSyncOrbit`, `libAction`,
    `lunarOmega = 8/65`, `lunarSyncOrbit_spec`, `_unique`, `_bound`, and `lunar_sync_lock` with 129/10000, 21/100,
    26/1000). It is sealed after LOCK-DATA lands.
- **D50 (2026-10-31, 13:50 UTC) Seal SO-2.** *(Scott: "I approve sealing SO-2".)* The frozen band statements
  (D49) are sealed by providers through the landed `lunar_barriers_65_v2` / `lunar_spin_confinement_65_v2`, after
  the Q11 rebuild of SO-FREEZE3, with a codex-1 seal audit (report docs/tracks/SO/audits/SO-FREEZE3-seal-audit.md).
- **D51 (2026-10-31, 14:15 UTC) Certificate applications are opt-in builds.** *(Scott: "Yes", to the
  orchestrator's proposal.)* Numerical certificates of physical systems (SO-2 band data, SO-3 lock data, LG00, and
  future applications) can take many CPU-hours and GB, so a plain `lake build` must not compile them.
  - The default library `KAM` builds only the import closure of its root (`roots := #[`KAM]`, no
    `.andSubmodules` glob). `scripts/gen_root_imports.py` keeps importing every core module (so every core theorem
    is still built by default) and excludes the certificate subtrees.
  - Each application gets its own non-default `lean_lib` with its own root file (`KAMLunarBand`, `KAMLunarLock`,
    and `KAMLG00` when LG00 lands), built deliberately through the serial capped driver. Module names and paths do
    not change, so existing builds are reused (verified with `lake build --no-build` before switching).
  - Frozen anchors sealed through heavy data (the band's `lunar_barriers` / `lunar_spin_confinement`, later the
    lock headline) are imported by their application's root, not by `KAM.lean`. Frozen definitions stay in core.
    The guard and manifest are unaffected; ABI and axiom checks for those anchors run with the opt-in build.
  - Future applications start as separate Lake packages (`applications/<name>/`, requiring the core); the
    existing ones keep their module names to avoid recompiling.
  - This amends the earlier rule that a plain `lake build` covers every theorem: it now covers every core theorem.
- **D52 (2026-10-31, 14:47 UTC) The lock data land at about 158 MB.** *(Scott: "approve", to the orchestrator's
  request to land the lock data at about 158 MB.)* The B3 cost levers, approved as engineering with no statement
  change, are: compact literals with a lock-owned decoder, six elaboration lanes and no decoded memos. They bring
  LOCK-DATA to about 158 MB, under 1 h of elaboration and about 21–22 CPU-h of kernel, with the margin unchanged
  (1.74 decades at 73.8°). This supersedes D48's figure of 131 MB. As under D48, there is no shrinking, and the
  files must stay below GitHub's 100 MB per-file limit.
- **D53 (2026-10-31, 17:16 UTC) Track W resumes at reduced size beside SO-3.** *(Scott: "Yes", to the orchestrator's
  proposal of the W sub-orchestrator plus 2 capped provers, the lock keeping priority.)* This amends the pause of
  2026-10-30, which said W returns once both SO tracks are done.
  - **Size:** the sub-orchestrator kam-1b and at most 2 Lean provers.
  - **Each prover:** one lean process at a time, capped at 4 GB (`systemd-run --user --scope -p MemoryMax=4G
    -p MemorySwapMax=0`), at nice 10 (the lock runs at nice 5). Builds pause while MemAvailable is below 8 GB.
  - **Worktrees:** reuse the existing W worktrees; put any new one on the HC volume.
  - **Audits:** codex-1 stays reserved for the lock's remaining audits (LOCK-DATA and the seal). New W audits wait for
    codex-3 (resets 5 Nov) unless the owner names another account. W1-CUBIC is already audited and lands now.
- **D54 (2026-10-31, 19:52 UTC) Audits continue on codex-1, for every track.** *(Scott: "please continue audits on
  codex-1 and do not complain about quota".)* This amends D53: W audits no longer wait for codex-3. The queued W
  audits (graph delta 8 and global review, W3-SETTING with W3-DIVISOR-F, W4-HOMOLOGICAL after its p₊ refactor) and the
  lock audits (LOCK-DATA, then the seal) all run on codex-1. Quota is not raised as an owner item.
- **D55 (2026-10-31, 23:44 UTC) The lock data plan: shared literals plus a 10 GB budget for heavy modules (option
  (c)+(b10)); lock source up to about 200 MB.** *(Scott: he chose "(c)+(b10) (Recommended)" and "Yes, up to ~200 MB"
  from the orchestrator's costed options; .drafts/LOCK-OPTIONS.md on inp-lockdata.)*
  - **Why:** the current 6 GiB split design needs 10,242 modules, 70–95 h and about 69 GB of build output.
  - **The plan:**
    - each heavy product's shared inputs are computed once as kernel-checked literals that its split modules
      import;
    - the heaviest modules may use up to 10 GB on the dedicated kernel lane, which waives the 8 GB-per-theorem rule
      for these lock data modules only;
    - a heavy lock module starts only when MemAvailable ≥ 12 GB, and track W's capped builds wait meanwhile.
  - **Estimate:** about 2–2.5k modules, 28–38 h on one lane, about 150–165 MB of source, about 14–17 GB of build.
  - **Size cap:** this lifts D52's figure for the lock data to about 200 MB (every file far below GitHub's 100 MB
    per-file limit).
  - **Unchanged:** the frozen `lunar_sync_lock`, N = 65, and the certificate.
- **D56 (2026-11-01, 00:12 UTC) Track LP launched: strong-AMD exponential safety (the Laskar–Petit conjecture,
  asymptotic form).** *(Scott: "if the audit passes, I want you to launch the campaign … prove the strongest, most
  badass version of the theorem you can"; "make LP your top priority".)*
  - **Proof and audit:** the source proof (docs/explorations/amd-crossing/A8) passed an independent refute-first
    audit, PASS WITH NOTES, with no blocking issue (A10).
  - **Target, strongest version:** the exact spatial Newtonian (1+n)-body problem below the sharp strong
    Laskar–Petit threshold, with no secular hypothesis:
    - time exp(c μ^(−1/(2(τ+1)))), with τ = n − 1/2 giving 1/(2n+1);
    - O(√μ) action drift;
    - no orbit crossing or collision, including for the osculating ellipses.
  - **Order:** the planar theorem first, then the spatial one. A resonance-tolerant sharp-threshold variant is a
    stretch goal.
  - **Running:** sub-orchestrator kam-lp (session kam-inp-c2) with at most 2 provers capped at 4 GB. LP has top
    priority for prover slots and the codex-1 audit queue.
  - **Overnight mode:** nothing is frozen. The exact statements wait in a freeze proposal for the owner's approval.
- **D57 (2026-11-01, 00:55 UTC) Audits run on codex-2.** *(Scott: "codex-2 has some usage credits, use that for the
  audits, ok?")* codex-2 is logged in. Its weekly plan reads 0 %, but it has usage credits. It carries the LP and W
  audits from now on: Sol medium, default tier, one audit at a time machine-wide, LP first. codex-1 finishes the audit
  already running on it. This resolves LP's OD-10 (audit capacity after codex-1 ran low).
- **D58 (2026-11-01, 07:16 UTC; orchestrator) Sealed frozen theorems may be imported by implementation modules.** AGENTS.md
  rule 9 quarantines only PROVIDERS and DRAFT_SORRY anchors. A SEALED frozen theorem is the audited source-facing
  interface, and any implementation module may import and apply it. That is the preferred way to consume it; its
  provider is never imported directly.
  - Precedent: KAM/Planetary/Exponential/Stopped.lean imports the sealed `KAM.Nekhoroshev.partialConvex_nekhoroshev`.
  - Track LP's LP3 (the sharp threshold without arithmetic hypothesis) uses the same theorem (LP OD-13).
- **D59 (2026-11-01, 08:27 UTC) Track LP: the recommended freeze rulings are approved.** *(Scott: "Approved", in reply
  to the LP outlook asking for rulings on LP's OD-1…OD-13.)* These settle the conventions of the LP anchors:
  - **OD-1:** the AMD is `strongAMD = ΣΛ − |L|` (orientation-free, MAIN (2)), with no prograde premise.
  - **OD-2 and OD-11, option (b):** every frozen meaning-carrying definition lives on its source carrier, with its
    characterization theorem: the thresholds on `OrderedActions`, and the strong AMD, Kepler and osculating elements
    through source subtypes. In the spatial case the anchors are restated through `spatialSource*` (review 4,
    resolution (A)). The total formulas stay internal helpers.
  - **OD-3:** the anchors keep MAIN's normalization `max ν = 1`. The general-mass version stays an ordinary theorem.
  - **OD-4:** τ > n − 1 is free, plus the τ = n − 1/2 corollary (exponent 1/(2n+1)).
  - **OD-5 and OD-9:** the crossing notion is canonical annuli, all-pair distances and the actual-velocity osculating
    annuli, with half gaps. The ordering of μ₀ is internal to the proof.
  - **OD-6:** new anchors only; P-EXP-SAFE is unchanged.
  - **Scope:** this approves the rulings, not yet the freeze itself. The exact final anchor and definition text
    (FREEZE-PROPOSAL draft 7, generated under these rulings) gets an independent statement audit and then goes to the
    owner for approval of the exact text, before anything enters `KAM/Frozen/` or `manifest/`.
- **D60 (2026-11-01, 08:50 UTC) Track W audits run in parallel on codex-1 and codex-2.** *(Scott: "can you launch more
  audits on codex-1 and codex-2 in parallel to clear th W lane up?")*
  - Up to 3 concurrent W audit sessions, each in its own worktree with `w_audit.sh`. This replaces the
    one-W-audit-at-a-time rule.
  - Proposed split:
    - W5 round 2, as deltas plus a separate full audit of action-angle and initial;
    - W8-ASM now;
    - the W6 delta when it is ready.
  - Replays stay capped (4 GB, MemAvailable ≥ 8 GB). Quota is not rationed (D54). An audit that hits an account limit
    resumes on the other account.
- **D61 (2026-11-01, 09:45 UTC) Seal W-NLW2.** *(Scott: "Approve, now get everything sealed and audited!", to the staged
  seal of `KAM.Wave.nlw2`.)*
  - **The edit:** the frozen body in `KAM/Frozen/Wave/Theorems/Nlw2.lean` changes from `by sorry` to
    `by exact KAM.Provider.Wave.nlw2 hm`, and `wave.nlw2.v1` becomes SEALED in the manifest. The text is in
    `.drafts/W/SEAL-NLW2-STAGED.md`.
  - **When:** as soon as these gates pass; no further owner go is needed:
    - PASS on W6 round 2, W8, the W8-FINAL delta, and W5's action-angle/initial after the F1 fix;
    - the type-equality and axiom checks re-run on the final merge;
    - a dedicated seal audit (codex) of the provider and the anchor body.
  - **Procedure:** as D26/D50. Everything lands on `main` (W5, W6, W8 with the provider, action-angle/initial), then
    the seal commit lands with its MANIFEST-CHANGES.md row.
- **D62 (2026-11-01, 10:50 UTC) Freeze and seal track LP's statements, draft 7 revision 1.** *(Scott: "approve draft 7",
  after reviewing the exact text: the review page of all 128 files, each sha256-checked against the verification
  record.)*
  - **The approval object:** branch `inp-lp-freeze7` at `de343000`: `docs/tracks/LP/FREEZE-PROPOSAL.md` and the 128
    files under `docs/tracks/LP/freeze/draft7/`, byte for byte. That is 5 anchors, 34 characterization theorems and 89
    definitions.
    - The anchors are LP0 `planar_strongAMD_barrier`, LP1 `planar_strongAMD_exponentialSafety` and LP1-H `…_halfInteger`
      (in `KAM.Planetary.StrongAMD`), and LP2 `spatial_strongAMD_exponentialSafety` and LP2-H `…_halfInteger` (in
      `KAM.Planetary.Spatial`).
    - Both τ = n − 1/2 corollaries are frozen as anchors.
    - The text includes option C: the Diophantine premise is the frozen `KAM.IsDiophantine` with ω_i = ν_i³/Λ_i³.
  - **Only change at freeze time:** the approval date and this decision number fill the docstring placeholders.
  - **Under the LP runbook (`docs/tracks/LP/freeze/RUNBOOK.md`):**
    - **Freeze:** the anchors start as DRAFT_SORRY, with manifest entries and the frozen-anchor guard.
    - **Graph:** the source dependency graph is built.
    - **Seals:** each sealed body is a one-line `by exact` to its provider. The seals need no further go, but only
      after a dedicated seal audit passes (as D61). Each seal gets a MANIFEST-CHANGES row citing D62.
  - **Not covered:** draft 8 (the LP3 anchors) needs its own approval.
- **D63 (2026-11-01, 11:05 UTC) Relaunch SO-3 (the lunar lock) and seal it.** *(Scott: "can you relaunch the SO-3
  stuff now? I want to get that subproblem sealed as well".)*
  - This ends the overnight hold on lock work. The plan is D55's (c)+(b10).
  - **Steps now, on this machine** (the lock-data morning plan):
    1. re-emit the full segmented tree in the D55 form, after first dechaining the ledger/plan data parts so the build
       can run wide;
    2. kernel-check the template representatives;
    3. split the Pass modules that exceed 10 GB.
  - **Then the full kernel chain:** on a remote machine if the owner provides one (LOCK-REMOTE). Otherwise here, with one
    10 GB heavy lane plus light lanes, gated on MemAvailable. Track LP's freeze build keeps priority while it runs.
  - **Then seal** the frozen lock anchors (LOCK-FREEZE Phase B). The seal needs no further go, but only after the full
    chain passes, the landing checks pass (`prebuild_heavy.py --check-all`, KAMLunarLock up to date) and a dedicated
    seal audit passes (as D50 and D61).
- **D64 (2026-11-01, 14:20 UTC) Freeze and seal track LP's LP3 statements, draft 8.** *(Scott: "approve draft 8", after
  reviewing the exact text on the review page; all three file hashes re-checked against the approval commit.)*
  - **The approval object:** branch `inp-lp-freeze8r` at `6c168945`: `docs/tracks/LP/FREEZE-PROPOSAL-DRAFT8.md`, plus,
    under `docs/tracks/LP/freeze/draft8/`, the two anchor texts and `manifest-entries.json`, byte for byte.
  - **The anchors:**
    - `KAM.Planetary.StrongAMD.planar_strongAMD_exponentialSafety_noArith`;
    - `KAM.Planetary.Spatial.spatial_strongAMD_exponentialSafety_noArith`.

    They are the sharp strong-AMD safety with no Diophantine hypothesis, with Nekhoroshev exponents a_n, b_n (track P's
    frozen `planetaryTimeExponent` / `planetaryDriftExponent`). There are no new definitions.
  - **Install:** in one pass, already sealed, as D62. The approval date and this decision number fill the placeholders;
    the providers are staged and Expr-checked; then 2 SEALED manifest entries and 2 MANIFEST-CHANGES rows. A dedicated
    seal audit and the landing (kernel replay, `#print axioms`) follow, with no further go needed.
- **D65 (2026-11-01, 14:25 UTC) Streamlined dependency graph for a fully proved track (LP).** *(Scott: "streamline the
  approval for the LP graph since it is fucking around 100% proved. save tokens".)*
  - When every anchor of a track is already proved, audited and sealed, its source graph is a provenance record.
  - **Extraction:** one pass by one extractor. LEAN_STATUS is set mechanically from LEAN_REFs that resolve on `main`.
  - **Checks:** the structural lint (coverage, edges, cycles, reachability) and ONE independent global review, instead
    of per-slice reviews.
  - **Labelling:** the graph header says so.
- **D66 (2026-11-01, 14:55 UTC) Magnetic field-line barrier: run the ε = 0.0012 fallback pilot.** *(Scott: "I would
  approve an ε = 0.0012 pilot as the fallback, can we launch that?")*
  - **The model:** the plan of `docs/explorations/plan-magnetic-barrier.md`, with ε = 3/2500 instead of 3/1000. At
    3/1000 the multiprecision solves stalled more than six orders short of the 10⁻²⁵ gate.
  - **Phase 1 (worker kam-mag, branch `mag-pilot`):** the numerical gate only. Reconstruct the producer from the plan,
    reusing `scripts/spin_orbit/hp*.py` and the v2 route scripts, and report the verdict.
  - **Phase 2:** the exact Lean statement goes to the owner for approval before any certificate emission or kernel
    run.
- **D67 (2026-11-01, 21:35 UTC) Lock source size: about 228 MB accepted.** *(Scott: "accept 228 MB for the lock".)*
  - This amends D55's ≈ 200 MB. The growth comes from splitting the side checks into their own modules, which run in
    parallel remotely, and from the Gram product modules (an emitter bug fix).
  - Every file stays far below GitHub's per-file limit.
- **D68 (2026-11-01, 21:35 UTC) Magnetic field-line barrier statement approved.** *(Scott: "approve the magnetic
  statement", after the review page of the exact text.)*
  - **The approval object:** branch `mag-pilot` at `a48eb432`: `docs/explorations/mag/FREEZE-PROPOSAL.md` and the seven
    draft files under `docs/explorations/mag/draft/` (magEps, magH0, magAlpha, magV, magField, magHamC,
    magnetic_barrier), byte for byte, ε = 3/2500.
  - **The state type** `ℝ × ℝ × ℝ` is accepted as an exception to AGENTS rule 7, consistent with the sealed lunar
    statements.
  - **Freeze:** the definitions frozen, and `magnetic_barrier` frozen as DRAFT_SORRY under `KAM/Frozen/Magnetic/`, with
    manifest entries. Only the approval date and the decision placeholders change.
  - **Seal:** as D63. After the certificate chain passes (on the CCX53), the landing checks and a dedicated seal audit,
    with no further go.
- **D69 (2026-11-01, 22:25 UTC) Overnight mode, acting on recommendations.** *(Scott: "push mag-pilot when the package
  is ready. go now into overnight mode - defer approvals and go with recs".)*
  - **Approvals:** decisions that would normally go to the owner take the orchestrator's recorded recommendation and
    are logged FOR OWNER in OVERNIGHT.md.
  - **Still excluded:** no new statement is frozen without the owner's approval of its exact text. The seals already
    approved (D63 lock, D68 magnetic) proceed when their gates pass.
  - **No remote job:** the CCX53 needs the owner's access, so nothing remote is started.
  - **mag-pilot:** once its packed-gate certificate package is committed, root-b8 pushes the branch to `origin` for the
    side campaign (lemma.farm).
- **D70 (2026-11-02, 08:15 UTC) Lock source about 265 MB; the remote run on a CCX63.** *(Scott: "accept 265 MB, I'll
  rent a CCX63, please continue".)*
  - **Size:** this amends D67's 228 MB. The growth comes from the graph re-split into 64-row chunks and the side-check
    split.
  - **Speedup:** the overnight choice of SOS option (a) in additive form (lock-owned RealLowerK, GraphK and LockGraphK
    plus 2 packed advice entries; core, band and the frozen statement untouched) stands.
  - **Remote run:** the full chain runs on a CCX63 (48 vCPU, 192 GB; about 17 lanes of 10 GB), which the owner rents.
- **D71 (2026-11-02, 23:30 UTC) Program B1 launched, in overnight mode.** *(Scott: "launch program B1", then "please go
  into overnight mode, defer all approvals and make as much progress on B1 as you can".)*
  - **Scope:** B0 and B1 of `docs/explorations/program-b-plan.md`: the exact surface of B1-T (finite confinement in a
    canonical cylinder) and B1-E (Cartesian oscillator confinement, including zero actions), then the region dynamics:
    stopped drift, first exit, continuation and transfer.
  - **Overnight rules:** defaults from plan §8 (B1 checker plus one instance; the Hénon–Heiles pilot goal).
    Approvals are deferred and logged FOR OWNER.
  - **Nothing frozen:** the headline theorems are proved as ordinary theorems in their exact final form, and a freeze
    proposal waits for the owner.
  - **Running it:** sub-orchestrator kam-b1 (claude-9), at most 2 provers (claude-2, claude-5), 4 GB caps, codex-2
    audits.
  - **Coordination:** reuse lemma.farm's first-exit API where it fits, and never edit its files.
- **D72 (2026-11-03, 07:27 UTC) Program B: freeze approved, B3 launched.** *(Scott: "approve all", answering the morning
  packet `docs/tracks/B/MORNING-2026-11-03.md`.)*
  - **Freeze:** B1-T `KAM.EffectiveStability.torus_confinement` and B1-E `.oscillator_confinement`, in the exact
    text of `docs/tracks/B/FREEZE-PROPOSAL.md` §2. Both are already proved, so they are frozen and sealed in one pass
    (one branch, one landing), with no DRAFT_SORRY stage.
  - **OD-B2:** the minimal premise list. **OD-B1, OD-B3 to OD-B15:** the overnight defaults are confirmed.
  - **B3 is ON:** the Hénon–Heiles literal instance (plan §4), starting with the exact ℚ(√2) coefficient layer
    (OD-B16). Its literal application theorem is the next candidate anchor; its exact text goes to the owner first.
  - **Optional anchors:** none. `checkOscChain_sound`, `checkTorusChain_sound` and `certifiedTorus_confinement`
    stay ordinary audited theorems (D40: do not freeze an evolving certificate serialization).
- **D73 (2026-11-03, 10:27 UTC) The Hénon–Heiles theorem text is approved.** *(Scott: "i approve the Hénon–Heiles theorem
  text".)* The approved text is `KAM.EffectiveStability.henonHeiles_confinement` exactly as in
  `.drafts/B/brief-B3-CERT.md` step 4 (inp-b1). For every initial point with both oscillator actions ≤ (1/12500)², the
  orbit exists beyond ±10¹⁰, is unique, keeps its actions below 1.01·10⁻⁸ and drifts by at most 1.2·10⁻⁹.
  - It is frozen and sealed in one pass once it is proved, as plan §2.4 and the D72 addendum recommend (one literal
    application theorem; the checkers stay unfrozen).
  - It lives in the opt-in application library `KAMHenonHeiles` (D51).
- **D74 (2026-11-06, 13:19 UTC) SJSU gate 2 is certified in Lean (program T2-CONF).** *(Scott: "YES - let's do GATE 2
  !!!!!!", after the scoping plan `docs/explorations/sjs-rigor-plan.md`, inp-bsjs 9712dacb3.)*
  - **Recommended defaults taken:** §6 decisions 1(a), 2(a), 3(a), 4(a), 5(a), 6(a), 7(a), 9(a) and 10(a).
    - T2-CONF only: finite-time confinement through `ApproxIntegral` plus a packed tube checker.
    - Model of record: SJSU18-O2 as published, with exact rationals.
    - Q: a sup-norm ball first.
    - δ = 10⁻⁶, T = 5·10⁹ yr.
    - Packed Fourier–Taylor checker; the generic layer in core and the data in an opt-in library (D51).
    - The model is frozen as generated, manifest-pinned data modules. B4×B5 is deferred.
    - Budget: ≤ 3 CPU-h of gates, then ≤ 75 CPU-h of production.
  - **Decision 8 (the X1 track) is deferred.**
  - **Order:** the numerical gates SR-1..SR-7 first, with no Lean before they pass. The exact frozen statement and
    data definition go to the owner for approval before any freeze.
- **D75 (2026-11-06, 14:45 UTC) T2-CONF model of record: the complex form of SJSU18-O2.** *(Scott: "approved", on gate SR-1,
  `docs/explorations/sjsu-g2-gates.md`.)* The frozen data definition is the published 7,941-coefficient
  rotation-invariant complex form, with z = (ξ − iη)/√2, and H defined as the real part of Σ c·zᵃz̄ᵇ. The 38,466-term
  real form is not rotation-invariant as exact rationals: its coefficients were rounded independently, so the charged
  part is about 2·10⁻³⁴. Phase 2 (Lean) is launched. The statement's eccentricity intervals and the radius of Q go to the
  owner with the exact text.
  - **2026-11-06 ruling (a):** the statement keeps two-sided eccentricity intervals [0.026, 0.062], [0.009, 0.085] and [0.006, 0.063], with the lower bounds proved by a φ-resolved grid enclosure (about 1 CPU-h). *(Scott: "(a)".)*
- **D76 (2026-11-06, 16:05 UTC) The exact text of the T2-CONF statement is approved.** *(Scott: "approved".)*
  - **Approved text:** draft v2 of `docs/explorations/sjsu-g2-t2conf-proposal.md` (inp-sjsu-g2 at 793d59797), audited by
    STMT-AUDIT-1, PASS WITH NOTES:
    - `sjsu_secular_confinement`, with Q a sup ball of radius 10⁻⁶ about z\*, T = 5·10⁹ yr, and two-sided eccentricity
      intervals [0.026, 0.062], [0.009, 0.085] and [0.006, 0.063];
    - the frozen data `sjsu18O2` (Re Σ c zᵃz̄ᵇ over 7,941 terms in 6 hash-pinned parts).
  - **Next:** prove it as an ordinary theorem, then freeze and seal it in one pass, byte-identical to the approved text.

- **D77 (2026-11-08, 10:35 UTC) Native-checked certificates are a separate, quarantined tier.** *(Scott: "approve D77, let's
  keep it on his repo for now, that's fine".)*
  - **Rule:** a result whose proof uses `native_decide` (or `Lean.ofReduceBool`/`ofReduceNat`) may live in this
    repository only in an opt-in library labelled as native-checked. No core module and no sealed proof may import it,
    the source lint's ban on these constructs stays in force everywhere else, and such a result is never frozen, sealed
    or counted among the sealed theorems. Its trust base is the kernel plus the Lean compiler, the C compiler and the
    runtime's big-number arithmetic.
  - **Original placement, superseded by D78.** Jaume's native-checked SJSU certificate on branch
    `codex/sjsu-native-certificate-20261107` of `lemma-farm/KAM-dev` was left in that repository at the time.
  - **When incorporating Jaume's work,** the representation-independent `numerical_certificate` interface and its soundness proof
    (standard axioms) may go into core; the native proof goes into its own opt-in library; the runtime speedups are
    added alongside the existing engine instead of rewriting the modules the sealed SJSU proof depends on; commits
    credit the author with a `Co-authored-by:` line.

- **D78 (2026-12-21, 14:13 UTC) Keep SJSU native proofs in KAM-dev.** Scott approved changing D77's
  placement decision. Its trust and sealing rules continue to apply.
  - Publish the Lean `native_decide` proofs, reproducible inputs or input generators, and cluster driver
    under `applications/sjsu/native/`. The opt-in library is `SJSUNative`. Keep build products, worker
    scratch files and large intermediate computations out of Git.
  - Allow `native_decide` only in `applications/sjsu/native/SJSUNative/`. Keep the other source checks,
    including the bans on direct uses of `ofReduceBool` and `ofReduceNat`. Core, standard-axiom
    applications, frozen statements and sealed proofs must never import this library.
  - Report compiler assumptions alongside the usual axioms. The native tier relies on the Lean and C
    compilers and runtime arithmetic, including GMP. It contributes no sealed results. The existing
    sealed secular theorem is unchanged.
  - This decision also covers the independent full Newtonian calculation. It does not record a merge
    of Jaume's secular branch. Credit his contributions as specified in D77 when incorporating them.
