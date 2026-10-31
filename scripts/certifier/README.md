# Small certifier tooling workflow

These Python tools produce **untrusted numerical advice**. A positive design
predicate is not a Lean certificate, a Diophantine proof, or a physical
confinement theorem. The complete checker and its soundness theorem remain the
acceptance boundary.

## Install and test

Use Python 3.12 or later on Linux. The pins below cover this small suite, not
every research script in the repository. Install into a dedicated environment:

```sh
python3 -m venv .venv-certifier
.venv-certifier/bin/python -m pip install -r scripts/certifier/requirements.txt
.venv-certifier/bin/python -B -I scripts/certifier/bounded_run.py --timeout 60 --cpu-seconds 45 -- \
  .venv-certifier/bin/python -B -I -m unittest discover -s scripts/certifier/tests -v
.venv-certifier/bin/python -B -I scripts/certifier/bounded_run.py --timeout 30 -- \
  .venv-certifier/bin/python -B -I scripts/apost_sharp/check_modconstb_v2.py
```

The suite covers exact route-B constant/condition comparisons under both cap
conventions, deliberately mismatched inputs, portable imports, unsupported
dimensions, short-cutoff tails, resource limits and route-selection failure
handling. The standalone comparison also runs 6,423 deterministic sampled
monotonicity checks. None of these commands invokes Lean or replays application
data.

The [CI workflow](../../.github/workflows/certifier-tooling.yml) runs these checks
and a small route-comparison smoke case on a GitHub-hosted runner. Its action
usage follows the official [checkout](https://github.com/actions/checkout) and
[setup-python](https://github.com/actions/setup-python) documentation.

## Compare candidate routes

```sh
.venv-certifier/bin/python -B -I scripts/certifier/compare_routes.py \
  --package R1 --residual 1e-30 --prefix 2 --json /tmp/kam-route-comparison.json
```

This runs the existing baseline A, classical A and classical B **design
formulas**, sequentially, for the same isoenergetic package. Each result has
input/source hashes, threshold and margin estimates, failure conditions,
displacement estimates, and measured Python time and memory. A changed package
or source hash prevents selection. A passing baseline remains eligible if an
alternative fails or runs out of time. The selected route is advice about what
to try next; it does not replace any previously certified witness.

`--input package.json` accepts the numerical dictionary used by
`thresholds_v2.package`, with rational scalars written as strings such as
`"1/70"`. `omega_star` is a list of numerical coordinates. The bounded comparator
currently supports `n=2`, `tau=kappa=1`, and one to three prefix stages. Both
`R1` and `H50` are existing design packages; neither comparison replays a lunar
certificate or constructs a new perturbed-model certificate.

The landed isoenergetic engine does not expose every sharper hypothesis of the
design formulas. These thresholds can therefore be optimistic relative to the
current checker. Weighted-ℓ¹, frequency-specific and hybrid selection, witness
emission, replay-cost prediction, and optimization across coordinate choices
remain separate work. Measured Python evaluation time is not Lean replay time.

## Emit a named Lean witness

The existing engine still checks the route supplied by its caller. Producers
can use `KAM.CertificateSharp.V2.AllWitness` rather than nested sums:

```lean
checkTorusCertificateV2 routeV2All c (AllWitness.bRefined w)
```

The other constructors are `sharp`, `aFrozen`, `aRefined`, `aRefinedR`, `aL1`,
and `bFrozen`. They retain the existing witness types and dispatch. The hybrid
has its separate existing engine `routeV2Hyb`.

## Resource receipts

`bounded_run.py --json receipt.json -- COMMAND ...` runs one command with one
CPU, lowered priority, one BLAS/OpenMP thread, a default 768 MiB address-space
limit, 30 CPU seconds, and 45 wall seconds. It captures bounded output and
records exit status, wall/CPU time and peak RSS. A timeout or process failure is
an execution outcome, not mathematical rejection. A memory allocation failure
may appear as an ordinary failed command; inspect its stderr.

`--rss-mib` adds a polled RSS cutoff for the direct child. Polling can overshoot
briefly. Address-space and CPU limits are per process, not aggregate budgets
for a parallel build. This tool does not coordinate other users' jobs or grant
permission for heavy replay. Its process cleanup concerns only the process
group it creates.

The adapter defaults to `scripts/apost_sharp` relative to its own file. An
explicit `KAM_V2_DIR` selects a different directory. The mirror loads in a
private package namespace; override mirrors should use relative imports for
their sibling helpers, as the bundled mirror does.
