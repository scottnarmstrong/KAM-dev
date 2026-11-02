# MAG-PACKED-GATE: the bit-exact mirrors of the packed route on the MAG certificate

All are untrusted tooling. The kernel re-checks every number. The runs are from 2026-11-02, each Python process
under `py_capped.sh` (8 GB, nice 10, `OMP_NUM_THREADS=1`).

| stage | script | box | result |
|---|---|---|---|
| Low jet chain | `mag_jet.py` (patched `jet_low_gen`) | 111 × 65 | 347 steps, slot width 392; 489 s, 6.0 GB max RSS |
| Full jet chain | `mag_jet.py` | 111 × 65 | 167 steps, slot width 384; 267 s, 2.6 GB; wanted radii ≤ 2.0·10⁻²⁵ |
| Gram core | `mag_tors.py` (`T.gram_core`) | DK box 223 × 131 | δ = 8.28·10⁻¹², β = 2.47, ε = 2.05·10⁻¹¹ |
| rounded torsion on the Low jet | `mag_tors.py` | 111 × 65 | passes, margin 0.226 (MAG's landed mirror: 0.23); book width 392 = jet width |
| invariance on the Full jet | `mag_tors.py` | 111 × 65 | rows 1.24·10⁻²³, 0, 1.49·10⁻²³, 1.36·10⁻²³ against err 7.3·10⁻²² |
| energy on the Full jet | `mag_tors.py` | 111 × 65 | 1.30·10⁻²⁶ against err 7.3·10⁻²² |
| packed frames at MAG's claims | `mag_tors.py` | 111 × 65 | **fail**: L 2.478 > 2.345, N 1.738 > 1.667, Nᵀ 2.874 > 2.712, T 3.912 > 3.658 |
| route witness at the packed frame bounds | `mag_witness_packed.py` | | okB, refinedCore (Xs, wf, okB, tail, final) pass; route margin 1.82 decades (MAG's: 1.94) |

**Invariance is far from tight on the packed route.** MAG's landed mirror reports 7.29·10⁻²² on row 2, 0.17 % below
err. The packed rows are about 50× below err. The landed value is dominated by the landed checker's own rounding
(cfgFull budget 10⁻²⁷ per product, product outputs kept up to ±169 × ±99), not by the torus's true residual. The
packed route multiplies exactly on the box and rounds once per reduce, at 2⁻¹²⁸.

**Frames.** The packed frame tests bound each entry by its weighted ℓ¹ norm on the strip (`nb + r`). The landed
tests use the joint corner bound (`rowCornerLeq`: signed exponents at the strip's vertices), which is sharper by
4–7 % here. MAG's claims are the landed values rounded up to 4 significant digits, so the packed tests reject them.
The claims are untrusted witness data, and `CertifiedTorus c ωstar` does not mention the witness. So the gate uses
a witness recomputed with MAG's own functions (`v2_r2.okB_at`, `v2_q.refinedCore`, the same as
`scripts/magnetic/mag_witness.py`). Its frame claims are the packed bounds rounded up, and its Hamiltonian claims
are MAG's: `MagP/WitnessP.lean` (`refinedWitP`), emitted by MAG's `emit_witness`. A packed corner bound would let
the packed route accept MAG's own witness; that is future core work.

**Constant wanted slots.** MAG's jet has `∂_J H = 1` (the program's constant 1) and structurally zero second
derivatives (the constant 0) among its wanted slots. The landed packed guard `jetWantedOk` rejects them.
`KAM/CertificateSharp/Packed/JetLift.lean` lifts them to the box, and the mirrors do the same
(`mag_tors.nodes_of`).
