# Frame conditioning pilot for the planar SJSU orbit

Floating-point experiments for [the conditioning note](../../../docs/explorations/sjsu-full-conditioning-ladder.md) and for [the note on bases and the quadratic chart](../../../docs/explorations/sjsu-full-basis-and-curvature.md). They ask one question about the [moving-frame method](../../../docs/explorations/sjsu-full-validated-integration.md): over a given time interval, how small can one initial frame keep the transported matrix and its inverse?

**Nothing here is validated arithmetic and nothing is a Lean claim.** The programs use binary64. They are independent of the external trajectory checker behind the [validated application](../validated/README.md). A few scripts read files of the native tools: the frame-fitting routine [balance.py](../native/checkpoints/balance.py), the output of the [Taylor pilot](../native/checkpoints/pilot.cpp), the calculators of the [tight](../native/quadratic/budget.py) and [staged](../native/quadratic/stages.py) quadratic designs, the [test of a supplied basis](../native/checkpoints/basis/README.md) and its [gap monitor](../native/checkpoints/basis/watch/README.md), and the stored 32-year example of the [quadratic driver](../native/tensor/README.md). Nothing else is shared.

## Files

| File | Purpose |
|---|---|
| [sjsu_tangent.cpp](sjsu_tangent.cpp) | Symplectic map for the four-body problem with its exact derivative. Records frame norms, element ranges and distances at every step. |
| [pilot.py](pilot.py) | Initial data, input files, frame fitting. |
| [validate.py](validate.py) | Checks the map, its first and second derivatives and three validated eccentricities against independent computations. |
| [ladder.py](ladder.py) | Fits one frame per horizon $10^3,\dots,10^9$ years and measures it in a second pass. |
| [lowerbound.py](lowerbound.py) | Lower bound for $BC$ that holds for every frame, from the stored samples of one pass. |
| [transfer.py](transfer.py) | Transports a frame fitted at one step size with another step size. |
| [growth.py](growth.py) | Norm of the flow derivative and of its inverse along the orbit. |
| [orbit.py](orbit.py) | Orbit without a frame: stored states and element extremes. |
| [resonance.py](resonance.py) | Follows the three-body critical angle along a stored orbit. |
| [summarize.py](summarize.py) | Prints the tables of the note from the ladder results. |
| [basis.py](basis.py) | Proposes an epoch basis for one horizon with the fitting routine of the checkpoint tools and tests it at every step. |
| [adjust.py](adjust.py) | Rescales the columns of a tested basis so that every row of the inverse has the same largest row sum over every step. |
| [crosscheck.py](crosscheck.py) | Runs the Taylor pilot of the checkpoint tools from a proposed basis and evaluates the basis on its samples. |
| [sjsu_curvature.cpp](sjsu_curvature.cpp) | The same map with its second derivative, for the quadratic chart. |
| [curvature.py](curvature.py) | Fits the initial curvature tensor of the quadratic chart and measures its norm at every step. |
| [designs.py](designs.py) | Compares the measured norms with the tight, staged and broad quadratic designs, using their own calculators. With `--sensitivity` it also prints how the largest radius responds to each norm. |
| [refit.py](refit.py) | Fits the chart of another basis on the kept samples of a first chart pass, without integrating again. |
| [export_axes.py](export_axes.py) | Writes a proposed basis as the plain matrix that `checkpoints/axes.py` reads, and runs the exact test of that tool on its stored samples. |
| [watchcheck.py](watchcheck.py) | Runs the [gap monitor](../native/checkpoints/basis/watch/README.md) of the checkpoint tools on a proposed basis and on the two bases stored there. |
| [taylorcheck.py](taylorcheck.py) | Runs the compiled gap monitor on the records of a Taylor pilot that started from a proposed basis: frame and directly inverted frame at every quarter-year vertex of each block of 50,000 years. With `--mode both` also the inverse from the symplectic form and the monitor's consistency diagnostics. |
| [starts.py](starts.py) | Turns the records of a finished Taylor pilot into the first table of start states for the [correction passes](../native/checkpoints/shooting.py) of the checkpoint tools. With `restart` it writes a new table from the states that a pass has corrected, so that the next pass renews the derivatives. |
| [passrun.py](passrun.py) | Runs one correction pass on any number of whole cluster nodes, for sites that allow few jobs, and reports gaps and corrections by tenth of the run. |
| [proofrun.py](proofrun.py) | Runs one stage of a prepared [proof plan](../native/README.md) on any number of whole nodes. Each slot goes through `native/jobs.py`. With `--chunk` it works outward from the epoch, so the blocks of a shorter duration are complete early. |
| [packs.py](packs.py) | With `proofrun.py --pack NAME` the finished blocks of a node go into one large file with an index instead of a folder each, and the order of work is kept in one small file per node. On a large shared file system the creation of many folders made whole nodes hang. `unpack` brings the blocks back as folders in node-local storage, checks digests and verifies each one with `native/jobs.py`. |
| [shorter.py](shorter.py) | Writes the plan of a shorter duration from the first rows of a longer plan's tables and copies its finished blocks there, so that they can be joined and audited as a theorem of their own. |
| [fewmaps.c](fewmaps.c) | A small library to preload on nodes with a low limit on open files. It makes Lean read small library files instead of keeping each one mapped. |
| [chartbound.py](chartbound.py) | A floor for the sampled $H$ of any chart tensor: the exact minimum on a subset of the sampled rows, by linear programming. Needs scipy. |
| [directions.py](directions.py) | Tests on the kept samples of a chart pass whether other column directions of the frame would do better. It fits a matrix near the identity together with the chart tensor by linear programming, and repeats the fit with every second sample held out. Needs scipy. |
| [export_pin.py](export_pin.py) | Writes a proposed frame and chart in the input format of the quadratic driver. |
| [tables.py](tables.py) | Prints the tables of the second note from the result files. |
| [results/](results) | Result files of the runs quoted in the note. |

## Model and method

The initial point is the planar centre of [Table.lean](../validated/SJSUFull/Analysis/Table.lean): the printed decimals of Sansottera, Locatelli and Giorgilli, Table 1, in the Poincaré reading, with $Gm_0=4\pi^2$ in AU and years. The program integrates in canonical heliocentric variables $(q_i,w_i)$, where $w_i$ is the Kepler velocity. The Sun-relative velocity is $v_i=w_i/(1+c_i)+\sum_j c_j w_j/(1+c_j)$. Norms are taken in the physical coordinates $(q,v)$: maximum absolute row sum.

The integrator is a symmetric splitting for Kepler motion plus the planetary interaction: $\mathrm{SABA}_4$ of Laskar and Robutel (scheme 4) in the ladders, and $\mathrm{ABA}(8,6,4)$ of Blanes, Casas, Farrés, Laskar, Makazaga and Murua (scheme 864) for the proposed bases and the quadratic chart. Each factor is an exact flow. The derivative of each factor is computed by the same formulas, so the tangent map is the exact derivative of the numerical map up to rounding and is symplectic. The inverse of a transported frame comes from the symplectic form. No matrix is inverted during a run.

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

The proposed bases and the quadratic chart of the second note. `P` holds a build of the [Taylor pilot](../native/checkpoints/pilot.cpp).

```sh
python3 validate.py --work $W/V --taylor-pilot $P/pilot --native ../native > results/validation.txt
python3 basis.py --work $W/G --seed results/fwd_h0.5.json --k 8 --out results/basis_fwd_1e8.json --also 864:1 864:0.25
python3 basis.py --work $W/G --seed results/bwd_h1.json --k 8 --out results/basis_bwd_1e8.json --also 864:1 864:0.25
python3 basis.py --work $W/G --seed results/fwd_h0.5.json --k 9 --out results/basis_fwd_1e9.json --inverse-ratio 6 --also 864:0.25
python3 basis.py --work $W/G --seed results/bwd_h1.json --k 9 --out results/basis_bwd_1e9.json --inverse-ratio 6 --also 864:0.25
python3 crosscheck.py run --pilot $P/pilot --basis results/basis_fwd_1e9.json --dir $W/P/fwd9 --pieces 100
python3 crosscheck.py check --snaps $W/P/fwd9 --seed $W/P/fwd9/frame.txt --basis results/basis_fwd_1e9.json --out results/crosscheck_fwd_1e9.json
python3 curvature.py --work $W/Z --basis results/basis_fwd_1e6.json --out results/curvature_fwd_1e6.json
python3 curvature.py --work $W/Z --basis results/basis_fwd_1e7.json --out results/curvature_fwd_1e7.json
python3 curvature.py --work $W/Z --basis results/basis_fwd_1e8.json --init results/curvature_fwd_1e7.json --out results/curvature_fwd_1e8.json
python3 curvature.py --work $W/Z --basis results/basis_fwd_1e9.json --init results/curvature_fwd_1e8.json --out results/curvature_fwd_1e9.json --blocks 20000 --segments 40 --jobs 4
python3 tables.py
python3 designs.py
python3 adjust.py --basis results/basis_fwd_1e8.json --out results/adjusted_fwd_1e8.json
python3 basis.py --work $W/GA --seed results/fwd_h0.5.json --k 8 --out results/adjusted_fwd_1e8.json --also 864:0.25
python3 export_axes.py --all results
python3 export_axes.py --check ../native --basis results/basis_fwd_1e8.json
python3 watchcheck.py --native ../native --work $W/watch --axes results/axes_fwd_1e8.txt --out results/watch_fwd_1e8.json
python3 watchcheck.py --native ../native --work $W/watch --axes results/axes_fwd_1e8_adjusted.txt --out results/watch_fwd_1e8_adjusted.json
python3 watchcheck.py --native ../native --work $W/watch --axes results/axes_fwd_1e9_adjusted.txt --design-years 1e9 --out results/watch_fwd_1e9_adjusted.json
(cd ../native && python3 checkpoints/watch.py build --out $W/watch/bin)
python3 taylorcheck.py --native ../native --build $W/watch/bin --snaps $W/P/fwd9 --basis results/basis_fwd_1e9.json --axes results/axes_fwd_1e9.txt --jobs 4 --out $W/TC/taylor_fwd_1e9.json --summary results/taylor_fwd_1e9.json --own $W/G/basis_fwd_T9_s864_h0.25_on_s864_h0.25.blocks.txt --rescaled results/adjusted_fwd_1e9.json
python3 taylorcheck.py --native ../native --build $W/watch/bin --snaps $W/P/fwd9 --basis results/basis_fwd_1e9.json --axes results/axes_fwd_1e9.txt --list $W/TC/list_fwd_form.txt --mode both --out $W/TC/taylor_fwd_1e9_form.json --summary results/taylor_fwd_1e9_form.json
python3 taylorcheck.py --native ../native --build $W/watch/bin --snaps $W/P/fwd9 --basis results/basis_fwd_1e9.json --axes results/axes_fwd_1e9_adjusted.txt --list $W/TC/list_fwd_adjusted.txt --jobs 4 --out $W/TC/taylor_fwd_1e9_adjusted.json --summary results/taylor_fwd_1e9_adjusted.json --own $W/GA/basis_fwd_T9_s864_h0.5_on_s864_h0.25.blocks.txt
python3 refit.py --result $W/Z/curvature_fwd_1e8.json --samples $W/Z/first_pass_samples_fwd.bin --basis results/basis_fwd_1e8.json --basis results/adjusted_fwd_1e8.json --out results/refit_fwd_1e8.json
python3 curvature.py --work $W/ZA --basis results/adjusted_fwd_1e8.json --records $W/Z/curv_fwd_T8_s864_h0.5_r0 --records-result $W/Z/curvature_fwd_1e8.json --records-samples $W/Z/first_pass_samples_fwd.bin --passes 2 --jobs 2 --out results/curvature_fwd_1e8_adjusted.json
python3 curvature.py --work $W/ZA9 --basis results/adjusted_fwd_1e9.json --records $W/Z/curv_fwd_T9_s864_h0.5_r0 --records-result results/curvature_fwd_1e9.json --records-samples $W/Z/first_pass_samples_fwd.bin --passes 2 --blocks 20000 --jobs 1 --efficiency-jobs 2 --out results/curvature_fwd_1e9_adjusted.json
python3 chartbound.py --result $W/Z/curvature_fwd_1e8.json --samples $W/Z/first_pass_samples_fwd.bin --basis results/basis_fwd_1e8.json --rows 250 --out results/chartbound_fwd_1e8.json
python3 designs.py --sensitivity
python3 directions.py --result results/curvature_fwd_1e9.json --samples $W/Z/first_pass_samples_fwd.bin --weights 1.27 1.59 0.13 --elasticities -1.27 -1.59 -0.13 --holdout --out results/directions_fwd_1e9.json
python3 export_pin.py --selftest ../native
python3 export_pin.py --basis results/basis_fwd_1e8.json --chart results/curvature_fwd_1e8.json --table ../native/bench/1000-F.hex --out results/chart_fwd_1e8.pin
```

The bases at $10^6$ and $10^7$ years use the same commands with `--k 6` and `--k 7`, and the backward charts the backward basis files. With `--segments` the first pass of `curvature.py` leaves restart records, and with `--jobs` every later pass runs as that many pieces side by side. A test with an unchanged chart reproduced the sequential pass bit for bit. The `refit.py` and `--records` commands above need a first pass of `curvature.py` made with `--segments 40`, and a hard link to its `.samples.bin` made while that pass runs. With `--records`, `--records-result` and `--records-samples` a run takes the restart records and the kept samples of the first pass of another run, also for a basis whose columns were rescaled by `adjust.py`. Over $10^6$ years the pieces for a rescaled basis agreed with a sequential pass of the same tensor to $2\cdot10^{-7}$ in $H$. That holds when the first pass started from a fitted tensor. When it started from zero, where its chart reaches $3\cdot10^5$, the pieces differed from the sequential pass by up to 6% in $H$ over a tenth of the run. The pieces inherit the rounding errors of the first pass, which grow with the size of its chart. A basis file holds the frame as integers times $2^{60}$ in the coordinates $(q,v)$, which is the `axes` array of `coarse.py`, and a second copy with the velocity rows negated for the backward direction as the checkpoint tables store it. `export_axes.py` writes the first form as 12 rows of 12 integers.

`taylorcheck.py` needs the 100 pieces that `crosscheck.py run` leaves, about 17 hours of one core for each direction, and a build of the gap monitor by `watch.py build`. A block of 50,000 years takes three to six seconds of one core. The whole run took 31 core-hours forward and 33 backward, on all cores of a laptop at once. Where a stored summary covers selected blocks, `block_starts` lists them. `--own` names the per-block file that the quarter-year test of `basis.py` leaves in its work folder. An existing output file is extended, so the same command resumes an interrupted run.

The first table of start states for a proof plan of $10^9$ years, one correction pass, and a table with renewed derivatives. `$T` holds the compiled proposal tools that [checkpoints/tools.py](../native/checkpoints/README.md) builds. The passes need a cluster: one takes about 4,500 core-hours for both directions together. Every node runs the same `work` command.

```sh
python3 starts.py states --run $W/P/fwd9 --out $W/S/states_fwd.bin
python3 starts.py fill --pilot $P/pilot --states $W/S/states_fwd.bin --side F --out $W/S/dense_fwd.bin
python3 starts.py table --native ../native --tools $T --side F --million-years 1000 --states $W/S/dense_fwd.bin --axes results/axes_fwd_1e9_adjusted.txt --out $W/S/full-fwd
python3 passrun.py work --native ../native --tools $T --out $W/S/full-fwd --pass 0 --group 16
python3 ../native/checkpoints/shooting.py merge --tools $T --out $W/S/full-fwd --pass 0 --group 16
python3 passrun.py report --native ../native --tools $T --out $W/S/full-fwd --pass 0 --group 16
python3 starts.py restart --native ../native --tools $T --from $W/S/full-fwd --pass 0 --out $W/S/full2-fwd
```

One stage of a proof plan on whole nodes. `$PLAN` is a directory made by `sjsu.py prepare`. Every node runs the same command, stage after stage, and `sjsu.py audit` ends the run. The [note](../../../docs/explorations/sjsu-full-basis-and-curvature.md#the-proof-jobs-on-whole-nodes) explains the preloaded library and gives the memory needed. `/tmp` counts as memory on nodes without disks.

```sh
gcc -O2 -shared -fPIC -o $W/fewmaps.so fewmaps.c -ldl
LD_PRELOAD=$W/fewmaps.so FEWMAPS_BYTES=400000 python3 proofrun.py --native ../native --out $PLAN --stage 0 --jobs 96
```

Each check in a basis file holds the largest row sum of every row of the frame and of the inverse over every step, as `frame_row_max` and `inverse_row_max`. `adjust.py` reads the second list. It multiplies column $j$ of the frame by the maximum of row $j$ of the inverse, divided by the geometric mean of the twelve maxima. Every row of the inverse then has the same maximum, which is the smallest $C$ for the given column directions and frame scale. The new frame needs its own run of `basis.py` for $B$.

The ladder deletes the stored samples of each pass. For the lower bound, keep the samples file of a second pass (a hard link made while the pass runs is enough) and run `lowerbound.py` on it.

One pass over $10^9$ years with a frame costs about 0.6 CPU hours at a one-year step on an Apple M5 core when the machine is otherwise idle. With $\mathrm{ABA}(8,6,4)$ at a half-year step it costs about 2.5 hours, and one sequential pass of the quadratic chart about 15 hours. A ladder to $10^9$ years makes two such passes for the last decade. The orbit without a frame takes about 15 minutes.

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
| `basis_fwd_1e*.json`, `basis_bwd_1e*.json` | Proposed bases: the frame as integers, the sampled fit, and the norms at every step on each flow tested. |
| `crosscheck_*.json` | The same bases on the Taylor pilot of the checkpoint tools. |
| `crosscheck_fwd_1e8_seedframe.json` | An earlier run of the Taylor pilot from another frame, on whose samples the same basis was evaluated. |
| `taylor_fwd_1e9.json`, `taylor_bwd_1e9.json`, `taylor_*_1e9_adjusted.json` | The billion-year bases, as fitted and adjusted, on the Taylor pilot at every quarter-year vertex, by `taylorcheck.py`: of the whole run for the fitted bases, and of selected blocks for the adjusted ones. They hold the largest norms, the maxima of the twelve rows of the inverse, the start years of the blocks checked as `block_starts`, and the maxima of the symplectic flow over the same blocks and over the others. These are the summaries. The record of every block stays in the work folder. |
| `taylor_fwd_1e9_form.json`, `taylor_bwd_1e9_form.json` | 26 blocks of each pilot run with both inverses of the gap monitor, the direct one and the one from the symplectic form, and its consistency diagnostics for each block. |
| `curvature_*.json` | The quadratic chart on those bases: the norm $H$ of each pass and the fitted initial tensor. The two for $10^9$ years ran before the every-step test of their bases had finished. Their `C` and the two radii derived from it were afterwards set from that test, and the value used at run time is kept as `C_sampled_at_run_time`. |
| `axes_*.txt` | The same bases as plain matrices for `checkpoints/axes.py`. |
| `watch_fwd_1e8.json` | The forward basis of $10^8$ years on the 13 gaps of the gap monitor, with the two stored bases and the symplectic flow over the same years. |
| `watch_fwd_1e9.json` | The forward basis of $10^9$ years on the same 13 gaps, with $T=10^9$ years in $C/T$. |
| `adjusted_*.json` | Bases with column lengths rescaled by `adjust.py`, in the format of the basis files, with the factors under `adjusted` and their own checks at every step. |
| `axes_*_adjusted.txt` | The adjusted bases as plain matrices for `checkpoints/axes.py`. |
| `watch_fwd_1e8_adjusted.json` | The adjusted forward basis of $10^8$ years on the 13 gaps of the gap monitor. |
| `watch_fwd_1e9_adjusted.json` | The adjusted forward basis of $10^9$ years on the same gaps, with $T=10^9$ years in $C/T$. |
| `refit_*.json` | Sampled $H$ of the chart fitted by `refit.py` for the unadjusted and the adjusted basis, from the samples of one first pass. Those for $10^9$ years use 20,001 samples, one per 50,000 years. |
| `chartbound_*.json` | The reweighted fit of the chart beside a floor that holds for every tensor on the same samples. |
| `directions_*.json` | The test of other column directions by `directions.py`: the three sampled norms before and after the fit, on the fitted samples and on the samples held out. |
| `curvature_*_adjusted.json`, `chart_*_adjusted.pin` | The chart of an adjusted basis measured at every step, in pieces from the first pass of the unadjusted basis, and the same chart for the quadratic driver. In the two files for $10^9$ years `records` names the stored files that hold the same basis and first-pass tensor; the names used at run time are kept under `names_at_run_time`. The last of the 40 pieces of each of those two passes was computed by a second process from the same input file with the same program. |
| `pieces_check_1e8.json` | The chart runs of $10^8$ years repeated with the second pass in 40 pieces, beside the stored sequential runs. |
| `chart_*.pin` | The frames and charts for $10^7$, $10^8$ and $10^9$ years as starting points for the quadratic driver. Proposals only. The two for $10^9$ years hold the tensor fitted on the samples of the first pass, which the second pass then measured at every step. |
| `tables_1e9.json` | Record of the final tables of the correction passes over $10^9$ years: gaps at the joins by tenth of the run, digests of both tables, and the proof plan made from them. The tables are not stored here. This is a proposal, not a proof. |
| `proof_1e7.json` | Receipt of the Lean proof over $10^7$ years in each direction: the statement, its assumptions, the cost, and digests of the tables and of the final module. The tables and proof files are not stored here. |
| `proof_1e8.json` | The same receipt for $10^8$ years in each direction. Its blocks are the first 40,000 per direction of the billion-year plan, joined with `shorter.py`. |
