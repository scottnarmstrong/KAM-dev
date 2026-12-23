# Fixed-point arithmetic for the ten-body model

This note describes the external interval program. Read it with Section 8 of
[the mathematical notes](notes/validation.pdf) and the [range calculations](validate/guards.py).
From the application directory, run `python3 -B validate/guards.py` and
`python3 -B validate/majorants.py` to check the arithmetic estimates.
These are checks of numerical inequalities. They depend on the stated C++
arithmetic and Python calculations. They cannot establish that the hypotheses
held at every step. See [the separate Lean procedure](formal/README.md) for
how a worker validates each proposed interval and its endpoints.

## Units and conventions

The primary problem has 27 position and 27 velocity components. The maximum absolute component is the vector norm, and the induced matrix norm is the maximum absolute row sum. Euclidean length is used for individual three-dimensional vectors and distances. The scaled time is 32 times elapsed Julian years, so the velocity stored is the physical velocity divided by 32. The nominal interval is 1/128 year. The two possible widths in scaled time are 1/4 and 1/8. A failed trial must be replaced by two successful half steps. The trial leaves the previously accepted endpoint untouched.

All ten bodies contribute to gravity. The 45 oriented edges are the nine radii followed by the 36 pairs in lexicographic order. The order of the planets is given in [model.json](inputs/model.json). The common solar acceleration in [nominal.hpp](validate/nominal.hpp) and its derivative in [jac.hpp](validate/jac.hpp) apply to every heliocentric equation. The output labels Earth–Moon and Pluto denote the corresponding system barycenters.

## Fixed-point rules

The production build uses C++20 with 64-bit limbs and the GCC signed and unsigned 128-bit types, on little-endian x86-64. Signed right shifts round down. The arithmetic code uses two's-complement bits. The optimized compiler command includes `-fwrapv`. The inputs to allowed arithmetic operations must satisfy the range proof even with this flag. In particular a test on the result of a product cannot justify an overflow during that same product.

* A state word is a signed 192-bit integer on the grid $u=2^{-160}$. It is stored as the unsigned low 128 bits and signed top 64 bits. Carry and borrow are computed explicitly. `times` uses a nonnegative integer multiplier and includes the carry from each low limb. The nonzero right shifts in the state code use fewer than 128 bits. The functions that test small absolute magnitudes check both the sign limb and low bits. The state-to-matrix conversion takes the top 128 bits.
* A matrix word is a signed 128-bit integer on the grid $v=2^{-96}$. The scalar formulas in [fixed.hpp](validate/fixed.hpp) discard less than five state units or two matrix units per multiplication. Section 8 of the [note](notes/validation.pdf) derives the formulas by powers of two. The initial rounded integers in [initial.h](validate/initial.h) are generated from exact rationals. The ODE comparison uses the exact input constants with explicit allowances for the arithmetic.
* An inverse square root is proposed by floating-point arithmetic followed by integer iterations. The positive candidate and its squared-product residual are tested. The real-variable proof uses this test and the multiplication error allowances. The same principle applies to reciprocal candidates at vertices and to the inverse matrices. Timing and other floating-point displays have no role in the inequalities.

### State convolutions

[The state product](validate/sparse.hpp) uses a high signed digit on the $2^{-50}$ grid. Round first at bit 50 of the stored integer, then at bit 110, taking the discarded signed residues on 50 and 60 bits respectively. The fields represent an exact split with weights $2^{-50},2^{-110},2^{-160}$. The carry tests in `Digits.put` include rollover in the low 128 bits. The products involving at least one of the top digits and the middle-middle product are retained, subject to two shifts per coefficient. The discarded part of a single product in state units is bounded by

$$2\cdot2^{59}2^{49}/2^{110}+2^{98}/2^{160}<1.$$

This gives $(n+3)u$ per degree-$n$ convolution. Zero suffixes of the first two digit arrays contribute exactly zero. In a square, symmetry doubles the off-diagonal digit products. The shifts of the accumulated signed dot products occur before recombination. The low limbs in the recombination are residues modulo their word sizes. The joined signed 192-bit result fits by the magnitude bound.

The domain matters. Displacements are at most 128, weights at most 8, and the nonconstant squared-distance coefficients and their degree multiples have magnitude at most 16 and 1056, respectively. A constant squared distance can be as large as 8192 in the scalar arithmetic. It goes through a separate scalar multiplication in the weight recurrence. Its high digit would not always fit the three-digit format. The state code writes zero into slot zero of the two squared-distance digit arrays and starts the dot products at one. Tests exercise 8192 as a scalar bound and 1056 as a split bound. The split is not a general conversion for arbitrary 192-bit inputs.

For 67 products put $q=129\cdot2^{50}$, $a=1057\cdot2^{50}$, $w=9\cdot2^{50}$, $f=2^{59}$ and $g=2^{49}$. The absolute bounds for the four accumulators are 67 times $\max(q^2,aw),(a+w)f,(a+w)g,f^2$. The middle sum bound also covers the two equal products of a square since $2q\lt a+w$. [guards.py](validate/guards.py) tests these inequalities and the combined low and high ranges.

### Tidal matrices and transport

The tidal convolutions use digits at 48 and 96 fractional bits. One floor of a cross sum costs less than one unit. Omitting the low-low terms costs at most one unit per summand. In this routine the constant squared distance fits in the high digit since $8193\cdot2^{48}<2^{63}$. The large constant is kept out of the nonconstant part of the radial recurrence. The initial coefficient of the scalar tidal polynomial uses a separate residual check.

[transport.hpp](validate/transport.hpp) splits each matrix-grid integer as $2^{51}a+b$ with $|b|\le 2^{50}$. The high digit corresponds to a grid with 45 fractional bits. Matrix entries in this product have magnitude at most 32 or 16. The absolute high digits therefore fit in 51 bits. The vector instructions multiply unsigned 52-bit inputs. For a signed scalar digit $d$ and a vector digit $y$, form $|d|(2^{51}+\mathrm{sign}(d)y)$ and account separately for $|d|2^{51}$.

* Both 52-bit halves of a high-high product are kept. After the offset is removed it contributes in units of $2^{-90}$.
* Only the high 52 bits are kept for a mixed product. Multiplication by two in the final sum accounts for the shift. The offset correction for that sum is the sum of the corresponding absolute scalar digits. The error per kept mixed product is less than $2^{-89}$.
* A skipped mixed product has a high digit below $2^{13}$ in absolute value. When a whole row is skipped, the bitwise OR of the absolute high digits is below this threshold. Thus each discarded mixed term costs at most $2^{-78}$. The omitted low-low term costs at most $2^{-92}$.
* There are at most $27\cdot37=999$ products, with at most twice as many mixed terms. Hence even $1998\cdot2^{52}<2^{64}$. All offset sums and signed recombinations fit by the tests in [guards.py](validate/guards.py). Only 54 of 56 lanes are read into the answer. Unused lanes do not enter any other lane's value.

The bounds in [majorants.py](validate/majorants.py) count every error, including shifts, degree truncation, parameter rounding and the discarded parts of all matrix products. The derivative residuals are operator bounds after summing the columns. For a block, [tails.hpp](validate/tails.hpp) takes degree-wise envelopes over the edge groups and charges the omitted suffixes using nonnegative scalar products with the rounding allowance added back. It also checks the sum of the nonconstant absolute squared-distance coefficients.

### Ranges before tests

[guards.py](validate/guards.py) enumerates bounds before the next test on the squared distances, radial recurrence, Newton iterations, assembled accelerations, tidal products, matrix transport, endpoint sums, tail envelopes and orbital conversions. Its quantities are unscaled magnitudes except where the shifts are explicit. It permits a full unit of real magnitude for elementary roundoff. The largest of those scalar intermediates is less than $2^{28}$ with the prescribed guards. The inverse-square approximation used in the recurrence has magnitude at most 37 from the positive square-root candidate below six. The state and variation integrations use the integer factors $(n+1)(n+2)/h^2$. The program checks the residual of each resulting coefficient. Valid input and accepted endpoint ranges are used inductively, including while forming a rejected trial.

For scalar multiplication with $|x|,|y|,|xy|<2^{28}$, the signed high limbs have magnitude at most $2^{60}+1$. The sum of two high-low products has magnitude below $2^{127}$. The low contributions to the state recombination occupy fewer than 127 signed magnitude bits. The product of high limbs after scaling to the matrix grid also fits, since replacing a real input by its high part changes it by less than $2^{-32}$. Integer candidates created from floating point have separate size and finiteness tests.

At a vertex, the inverse proposal has a row sum at most $2^{61}$ on its integer grid, checked incrementally. Each individual candidate entry is strictly below $2^{61}$ in magnitude. The frame row sum on the grid floored to 57 bits is bounded by $64\cdot 2^{57}+54$. Hence the complete residual row, also allowing the identity, has magnitude at most $2^{86}+2^{61}(64\cdot 2^{57}+54)<2^{127}$. The real inverse estimate adds back the floor error before dividing by one minus the residual bound.
