# Frame conditioning pilot for the planar SJSU orbit

Floating-point experiments for [the conditioning note](../../../docs/explorations/sjsu-full-conditioning-ladder.md). They ask one question about the [moving-frame method](../../../docs/explorations/sjsu-full-validated-integration.md): over a given time interval, how small can one initial frame keep the transported matrix and its inverse?

**Nothing here is validated arithmetic and nothing is a Lean claim.** The programs use binary64. They are independent of the external trajectory checker behind the [validated application](../validated/README.md) and share no code with it.

## Files

| File | Purpose |
|---|---|
| [sjsu_tangent.cpp](sjsu_tangent.cpp) | Symplectic map for the four-body problem with its exact derivative. Records frame norms, element ranges and distances at every step. |
| [pilot.py](pilot.py) | Initial data, input files, frame fitting. |
| [validate.py](validate.py) | Checks the map, its derivative and three validated eccentricities against independent computations. |
| [ladder.py](ladder.py) | Fits one frame per horizon $10^3,\dots,10^9$ years and measures it in a second pass. |
| [lowerbound.py](lowerbound.py) | Lower bound for $BC$ that holds for every frame, from the stored samples of one pass. |
| [transfer.py](transfer.py) | Transports a frame fitted at one step size with another step size. |
| [growth.py](growth.py) | Norm of the flow derivative and of its inverse along the orbit. |
| [orbit.py](orbit.py) | Orbit without a frame: stored states and element extremes. |
| [resonance.py](resonance.py) | Follows the three-body critical angle along a stored orbit. |
| [summarize.py](summarize.py) | Prints the tables of the note from the ladder results. |
| [results/](results) | Result files of the runs quoted in the note. |

## Model and method

The initial point is the planar centre of [Table.lean](../validated/SJSUFull/Analysis/Table.lean): the printed decimals of Sansottera, Locatelli and Giorgilli, Table 1, in the Poincaré reading, with $Gm_0=4\pi^2$ in AU and years. The program integrates in canonical heliocentric variables $(q_i,w_i)$, where $w_i$ is the Kepler velocity. The Sun-relative velocity is $v_i=w_i/(1+c_i)+\sum_j c_j w_j/(1+c_j)$. Norms are taken in the physical coordinates $(q,v)$: maximum absolute row sum.

The integrator is $\mathrm{SABA}_4$ of Laskar and Robutel for Kepler motion plus the planetary interaction. Each factor is an exact flow. The derivative of each factor is computed by the same formulas, so the tangent map is the exact derivative of the numerical map up to rounding and is symplectic. The inverse of a transported frame comes from the symplectic form. No matrix is inverted during a run.

For each horizon the ladder makes a pass with the previous frame, refits the frame to 20,000 samples, and makes a second pass with the new frame. **The reported $B$ and $C$ are maxima over every step of the second pass**, not over samples.

## Reproduce

Python 3 with NumPy, SciPy and mpmath, and a C++17 compiler. The drivers compile the program into the work directory. `W` is any scratch directory.

```sh
python3 validate.py --work $W/V
python3 ladder.py --work $W/C --out results/fwd_h1.json --h 1 --kmax 9 --search
python3 ladder.py --work $W/E --out results/bwd_h1.json --h 1 --kmax 9 --dir -1 --search
python3 ladder.py --work $W/S --out results/control_fwd_h1.json --h 1 --kmax 8 --search --a-uranus 19.2232635458410572
python3 summarize.py results/fwd_h1.json results/bwd_h1.json
python3 transfer.py --work $W/X --frames results/fwd_h1.json --k 8 --h 0.5 --out results/transfer.jsonl
python3 transfer.py --work $W/X --frames results/fwd_h0.5.json --k 9 --h 0.25 --out results/transfer.jsonl
python3 growth.py --work $W/X --frames results/fwd_h1.json --k 8 --out results/growth_table1_1e8.csv
python3 orbit.py --work $W/R --tag orbit_fwd_h1 --years 1e9
python3 resonance.py --states $W/R/orbit_fwd_h1.states.bin --out results/resonance_fwd_h1.json
python3 orbit.py --work $W/R --tag orbit_fwd_hq_1e8 --years 1e8 --h 0.25
python3 resonance.py --states $W/R/orbit_fwd_hq_1e8.states.bin --out results/resonance_fwd_h0.25_1e8.json
python3 orbit.py --work $W/R --tag orbit_control_h1_1e8 --years 1e8 --a-uranus 19.2232635458410572
python3 resonance.py --states $W/R/orbit_control_h1_1e8.states.bin --out results/resonance_control_fwd_h1_1e8.json
```

The ladder deletes the stored samples of each pass. For the lower bound, keep the samples file of a second pass (a hard link made while the pass runs is enough) and run `lowerbound.py` on it.

One pass over $10^9$ years with a frame costs about 0.6 CPU hours at a one-year step on an Apple M5 core when the machine is otherwise idle. A ladder to $10^9$ years makes two such passes for the last decade. The orbit without a frame takes about 15 minutes.

## Result files

| File | Content |
|---|---|
| `fwd_h1.json`, `fwd_h0.5.json`, `fwd_h0.25.json` | Forward ladders at steps of 1, ½ and ¼ year. Each decade stores $B$, $C$, the fitted frame, the element extremes and the defects. |
| `bwd_h1.json`, `bwd_h0.5.json` | Backward ladders. |
| `control_fwd_h1.json` | Forward ladder for the control orbit with the axis of Uranus raised by $10^{-4}$ AU. |
| `tables.md` | Output of `summarize.py` for the five ladders on the Table 1 orbit. |
| `lowerbound_fwd_h1_1e8.json`, `lowerbound_fwd_h1_1e9.json`, `lowerbound_fwd_h0.5_1e9.json`, `lowerbound_bwd_h1_1e9.json` | Frame-independent lower bounds. |
| `transfer.jsonl` | Frames transported with a step other than their own. |
| `rounding.jsonl` | The same frame and step with fused multiply-add disabled (`SJSU_CXXFLAGS=-ffp-contract=off`). |
| `growth_table1_1e8.csv`, `growth_table1_1e9.csv`, `growth_table1_bwd_1e9.csv`, `growth_control_1e8.csv` | Norms of the flow derivative and its inverse, every tenth of 20,000 samples. |
| `resonance_fwd_h1.json` | Critical angle and pendulum comparison over $10^9$ years. |
| `resonance_fwd_h1_1e8.json`, `resonance_fwd_h0.5_1e8.json`, `resonance_fwd_h0.25_1e8.json` | The same over the first $10^8$ years at three steps. |
| `resonance_control_fwd_h1_1e8.json` | The control orbit, whose critical angle circulates. |
| `resonance_*.series.csv` | About 2,000 points of the critical angle and of the running-mean axes for each of these runs. |
| `orbit_fwd_h1_1e9.summary.txt` | Element extremes over every step of the $10^9$-year orbit. |
| `validation.txt` | Output of `validate.py`. |
