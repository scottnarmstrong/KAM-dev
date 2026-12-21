# A second inverse limit for the billion-year test

A proposed frame can pass the local residual tests and still have a large inverse. The [Lean comparison](../../validated/SJSUFull/Reserve/Design.lean) gives another option. The **same duration** can be tested at a smaller initial radius with more than twice the permitted inverse row sum. The dynamical claim still needs every block in both directions.

| Billion-year plan | Maximum proposed inverse row sum | Upper bound on true inverse norm | Physical half-width | Normalized charge at most |
|---|---:|---:|---:|---:|
| Original with the sharper estimate | 11,000,000,000 | 11,011,000,000 | $10^{-31}$ | 0.883548 |
| `--billion-reserve` | 26,000,000,000 | 26,026,000,000 | $10^{-32}$ | 0.861096 |

Both rows use a frame limit of 6, 160 fractional bits for the state and 96 for the frame. The total charge must be at most 0.9. The original, slightly looser estimate of 0.897151 also remains valid. The sharper proof uses a more precise inverse bound for exactly the same numerical tests. The alternative plan uses a smaller radius in frame coordinates. This reduces the quadratic term enough to cover the larger inverse bound.

A smaller physical box also makes errors in the central trajectory more expensive relative to the box. One cannot keep shrinking it indefinitely. The new option addresses a specific failure of the original inverse limit. Every inverse residual, polynomial residual, orbital bound, initial state and interface still needs to pass.

## Use on the cluster

Follow [the usual preparation instructions](../README.md#prepare-a-longer-run) in a checkout with this feature. Use an engine built after building the opt-in Lean application. Choose one set of tables. To start directly at the smaller radius, only the second preparation is needed. The example uses an engine built with `--with-rust` or `--with-c`. It prepares the two plans without checking any blocks.

```sh
python3 -I sjsu.py prepare --engine "$work/fast" --million-years 1000 \
  --pieces 400000 --forward "$work/F.bin" --backward "$work/B.bin" \
  --method c --symmetric --out "$work/original"
python3 -I sjsu.py prepare --engine "$work/fast" --million-years 1000 \
  --pieces 400000 --forward "$work/F.bin" --backward "$work/B.bin" \
  --method c --symmetric --billion-reserve --out "$work/reserve"
```

If the original run failed, inspect the first affected block with [the checkpoint diagnostics](../checkpoints/README.md#inspect-the-data). The diagnostics accept `--billion-reserve` for this plan. A proposed inverse row sum between 11 and 26 billion can pass the new bound. This does not predict whether the rest of the block will pass.

### Reuse successful original blocks

Once the original workers have stopped, the following commands **copy verified leaf proofs** and inspect what remains. Keep both plan directories on shared storage with room for a second copy of the successful proof files. The inputs, engine, driver, piece length, fanout, arithmetic, method and all other settings must match. A previous version of the driver requires a fresh plan.

```sh
python3 -I sjsu.py retain --original "$work/original" --out "$work/reserve"
python3 -I sjsu.py status --out "$work/reserve"
```

This step verifies each existing source, compiled interface digest, axiom report and receipt against the original plan. It copies the block artifacts unchanged and records the original plan's identity in the new receipt. The original directory is left intact. The optional `--first` and `--stop` bounds restrict the copy to a half-open range of stage-zero slots. The command can resume, and checks existing destinations.

Use the [ordinary cluster driver](../allocation/README.md) with the reserve directory, starting at stage zero. The remaining blocks run under the new bound. All joins are rebuilt. [Lean proves](../../validated/SJSUFull/Reserve/Relax.lean) that a segment with the stronger inverse limit satisfies the weaker one at exactly the same indices and endpoints. The final [four-body theorem](../../validated/SJSUFull/Reserve/Result.lean) is for the **smaller** physical radius. The audit includes one compiled decision per leaf. Its total CPU seconds include the retained proofs, whose count and original CPU cost are also shown separately.

Do not reuse a block if a selected starting state or frame has changed. A new basis changes the checkpoint table. Regenerate and verify the corresponding proofs in a fresh plan.

## Small test

The first command tests the two declarations generated for the full horizon without running Lean. The next two run half a year or a year and a half in each direction. They deliberately shrink the backward starting frame by a factor of 256, leaving the state fixed. The maximum proposed inverse on the input rows reaches about 17.33 billion in the first example and 18.32 billion in the second. The strict test rejects the backward proof. The test copies a successful strict forward proof, completes the other direction with the reserve limit and audits the join.

```sh
python3 -I reserve/test.py
python3 -I reserve/test.py --engine "$work/fast" --pieces 1
python3 -I reserve/test.py --engine "$work/fast" --pieces 3 --symmetric
```

The local exercise demonstrates recovery of the original proof and the loss of one power of ten in the radius. It gives no evidence that the full inverse or residual bounds hold for a billion years.
