# Moving the starting states to another machine

The model is [SS9-1969](../../inputs/model.json), advanced from its epoch.
The optional file `ss9-250000-inputs.tar` holds the 1,002 starting
states and frames through 250,000 years. It is a data file, 48,742,400
bytes, with no executable or Lean proof inside. It is kept separately
from Git. A standard Git checkout alone can run the
[small pilot](../../formal/README.md#reproduce-the-three-timings)
or [regenerate the inputs](../../formal/README.md#preparing-all-the-starting-points).
The timing estimate prices the remaining generation separately.
Use `--ready 250000` only when all these files are available.

Each of the [1,002 records](inputs-250000.sha256) should be
47,968 bytes. There are 601 files for years 0 through 150,000
and 401 for years 150,000 through 250,000, in steps of 250.
At the common date the state is identical and the frames differ.
The archive has no independently sampled late states. Those come
from the [trial inputs](../../million/seeds/manifest.json).

## Verify and use a copy

Use Bash with GNU tar and coreutils on Linux. Start in
`applications/planetary-stability`. Let `incoming` name the directory
containing the tar file. Set `work` as in the
[build guide](../../formal/README.md). Extract into a fresh folder.
Read the expected digest from this repository before opening the tar file.

```sh
set -euo pipefail
app=$PWD
x=$app/reports/external
(cd "$incoming" && sha256sum -c "$x/ss9-250000-inputs.tar.sha256")
mkdir "$work/received"
tar -xf "$incoming/ss9-250000-inputs.tar" -C "$work/received" --no-same-owner
(cd "$work/received" && sha256sum --quiet -c "$x/inputs-250000.sha256")
python3 -B million/checkpoints.py "$work/received" --audit 250000
```

The last command checks the starting files against the original data
and restores the additional trial seeds. After building your own engine
on a compatible machine, these commands produce and check a **production**
kit with the same two independent trial dates used in our test.

```sh
python3 -B million/kit/bundle.py "$work/engine" 250000 "$work/ready.tar.gz" \
    --checkpoints "$work/received" --trial 963250 999750
mkdir "$work/production"
(cd "$work" && sha256sum -c ready.tar.gz.sha256 && tar -xzf ready.tar.gz -C production)
kit=$work/production/ss9-million
(cd "$kit" && ./run check && ./run jobs > "$work/jobs.jsonl")
cmp "$work/jobs.jsonl" cost/calendar/calendar.jsonl
(cd "$kit" && ./run plan 4 && ./run work 4 0 1999 --compact --dry-run)
```

The dry run should cover years 249,975–250,000. The
[test record](transport.json) also includes the last tasks of stages
0, 3 and 19. Planning a job is separate from checking its proof.
We compared the entire 20-stage calendar with the one in Git and
verified that replacing the last input with the epoch checkpoint
in a test copy caused the audit to fail. We then
[ran the actual last task of stage 4](../edge/README.md), tested
a restart and checked both sides of the endpoint at year 250,000.

## Make the same tar file from existing inputs

First obtain the complete folder `$work/inputs`. Use the
[import or regeneration commands](../../formal/README.md#preparing-all-the-starting-points)
with the year 250000. The archive uses the order in the file list
and uniform header values to avoid encoding a user name or local path.

```sh
set -euo pipefail
export LC_ALL=C
x=$PWD/reports/external
python3 -B million/checkpoints.py "$work/inputs" --audit 250000
mkdir "$work/send"
awk '{print $2}' "$x/inputs-250000.sha256" > "$work/send/paths.txt"
(cd "$work/inputs" && sha256sum --quiet -c "$x/inputs-250000.sha256" &&
    tar --format=ustar --numeric-owner --owner=0 --group=0 --mode=0644 --mtime=@0 \
      --no-recursion -cf "$work/send/ss9-250000-inputs.tar" --files-from "$work/send/paths.txt")
(cd "$work/send" && sha256sum -c "$x/ss9-250000-inputs.tar.sha256")
```

We unpacked the tar file and made it again with these options. Both
copies matched [this digest](ss9-250000-inputs.tar.sha256) byte for byte.
The public [record check](../../check.py) also matches every line of
the inventory to the original input hashes. To check the actual data
one needs a copy of the inputs or the archive.
