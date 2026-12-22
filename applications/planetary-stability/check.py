#!/usr/bin/env python3
"""Check the evidence index, assumptions and CPU arithmetic. No proof regeneration."""
from fractions import Fraction
from pathlib import Path
import json
import re
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
from cost import estimate as c
from src import model

DATA = BASE / "reports"
check = c.require


def record(name):
    return c.read(DATA / (name + ".json"))


def manifest():
    entries = {}
    for line in (BASE / "SHA256SUMS").read_text().splitlines():
        sha, rel = line.split("  ", 1)
        f = BASE / rel
        check(rel not in entries and f.resolve().is_relative_to(BASE), f"bad path {rel}")
        check(not f.is_symlink() and f.is_file() and c.digest(f) == sha, f"changed {rel}")
        entries[rel] = sha
    for folder in ("reports", "inputs", "cost/measurements"):
        for f in (BASE / folder).iterdir():
            if f.is_file() and f.suffix != ".md":
                check(f.relative_to(BASE).as_posix() in entries, f"unlisted {f.name}")
    print(f"PASS  {len(entries)} hashes, including timing and theorem records")


def assumptions(name, expected_targets, prefix, count, ticks, field="passed"):
    raw = (DATA / name).read_text()
    expected = {"propext", "Classical.choice", "Quot.sound"}
    for i in range(count):
        m = f"{prefix}From{i*ticks}To{(i+1)*ticks}"
        expected.add(f"_private.{m}.0.{m}.{field}._native.native_decide.ax_1_1")
    reports = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", raw)
    check([target for target, _ in reports] == expected_targets, f"{name} declarations")
    for target, raw_names in reports:
        names = [word.strip() for word in raw_names.split(",")]
        check(len(names) == len(expected) and set(names) == expected, f"{target} assumptions")


def solar():
    check(model.manifest() == c.read(BASE / "inputs/model.json"), "epoch conversion")
    for y, steps, swaps in [(170000, 21922591, 1254), (200000, 25763427, 1462)]:
        a, b = record(f"external-{y}"), record(f"radial-{y}")
        run = record(f"integration-{y}")
        finish = y == 200000
        check(a["model"] == b["model"] == "SS9-1969" and
              a["production"] == a["complete"] == run["complete"] == finish and
              run["files"][-1]["through"] == y and run["files"][-1]["target"] == 200000
              and run["steps"] == steps and run["blocks"]*25 == y and
              a["direction"] == "forward" and
              a["years"] == b["years"] == y and a["steps"] == b["steps"] == steps
              and 2*steps == 256*y + a["half_steps"], "external step counts")
        check(a["radial_reversals"] == b["transverse_roots"] == swaps and
              not b["unresolved_intervals"] and sum(b["integer_dates_by_sign"]) == y+1,
              "separate radial certificate")
    prefix = record("prefix-170000")["sha256"]
    last = record("integration-170000")["files"][-1]
    check(prefix["run.log"] == last["digest"] and prefix["annual.bin"] == last["annual_sha256"]
          and prefix["t170000.bin"] == last["end_sha256"] and
          all(f"t{y}.bin" in prefix for y in range(150000,170001,250)), "170,000-year prefix")
    env = c.read(c.DATA/"environment.json")
    overlap = record("overlap")
    archived = overlap["archive"]
    check(overlap["knots"] == 801 and overlap["through"] == 200000
          and c.digest(DATA/"direct.json") == overlap["survey"] == record("angles")["direct"]
          and prefix["t150000.bin"] == env["checkpoint_at_150000"]
          and prefix["t150250.bin"] == env["checkpoint_at_150250"] and
          all(archived[f"results/to200000/t{y}.bin"] == prefix[f"t{y}.bin"]
              for y in range(150250,170001,250)), "copied checkpoints")
    screen = record("screen-review-170000")
    check(c.digest(DATA/"screen-170000.json") == screen["result"] and
          screen["windows"] == 681 and screen["steps"] == 687 and
          screen["proposals_replayed"] and not screen["intervals_connected"], "local trials")
    old = record("previous-250-record")
    files = old["artifacts"]
    check(old["steps"] == 32351 and
          c.digest(DATA/"previous-250-theorem.txt") == files["SS9Certified.lean"] and
          c.digest(DATA/"previous-250-assumptions.txt") == files["SS9Certified.log"],
          "earlier chain")
    assumptions("previous-250-assumptions.txt", ["SS9Certified.accepted",
                "SS9Certified.orbit", "SS9Certified.epoch"], "SS9", 250, 128)
    seed = [json.loads(s) for s in (DATA/"previous-250.txt").read_text().splitlines()
            if s.startswith("{")]
    check(seed[0]["anchored"] and seed[0]["steps"] == old["steps"] and
          seed[1]["plan"] == old["plan"] and seed[1]["olean"] == files["SS9Certified.olean"]
          and seed[1]["native_decisions"] == seed[2]["leaves"] == 250 and
          seed[1]["ticks"] == seed[2]["ticks"] == [0,32000], "earlier import")
    pilot, radial = c.read(c.DATA/"verified.json"), record("first-25-crossing")
    check(radial["engine"] == pilot["engine"] and
          radial["annual_decisions"] == pilot["years"] and
          radial["steps"] == pilot["steps"] and
          radial["crossings"] == radial["observation_decisions"] == 1, "25-year crossing")
    print("PASS  nine epoch vectors, external counts, prior 250-year proof and new pilot")


def numerical():
    d, obs, obj = record("direct"), record("observations"), record("direct-table-lean")
    a, geom = record("variations"), record("geometry")
    cross, structure = record("comparison"), record("variation-checks")
    check(c.digest(DATA/"direct.json") == obs["source"] == obj["run"] == cross["source"]
          and d["files"]["extrema.f64"] == obj["raw"] and
          d["through"] == obs["through"] == obj["years"] == 1000000 and
          d["steps"] == obs["ticks"] == 256000000 and obs["observations"] == 256000001
          and obs["all_radii_in_bands"] and obs["all_energies_in_test_range"] and
          obs["blocks"] == obj["rows"] == obj["group"]*obj["decision_groups"] == 40000
          and obs["radial_switches"] == obj["sign_changes"] == 4212, "direct survey")
    check(c.digest(DATA/"variations.json") == geom["result"] == structure["survey"]
          == cross["reference"] and
          (a["start"],a["through"],a["steps"]) == (150000,1000000,108800000) and
          a["frequency"]*(a["through"]-a["start"]) == geom["times_examined"]-1
          and geom["bands_passed"] and structure["checked"] == 9400 and
          cross["common_points"] == 170001 and cross["directions_agree"] and
          cross["direct_switches"] == cross["comparison_switches"] == 3084,
          "second survey")
    peak = a["extrema"]["inverse"]
    check(peak == geom["frame"]["inverse"] and peak["year"] == 963496.296875 and
          .8*649995000 < peak["value"] < 649995000, "inverse reserve")
    print("PASS  numerical surveys over 1,000,000 and 850,000 years (sampled values only)")


def planets():
    a, b = record("kepler47-250"), record("kepler47-lean")
    table = BASE / "exoplanets/kepler47/table7.txt"
    check(c.digest(table) == a["model"]["sha256"] and
          [len(s.split()) for s in table.read_text().splitlines() if not s.startswith("#")]
          == [6]*7 and a["model"]["bodies"] == ["A","B","b","d","c"], "Table 7")
    check(a["years"] == 250 and a["steps"] == b["steps"] == 256000 == b["ticks"]
          and b["decisions"] == 500 and [a["orbits"][k]["positive_ray_crossings"]
          for k in ("B","b","d","c")] == [12259,1902,490,302], "Kepler-47")
    check(c.digest(DATA/"kepler47-theorem.txt") == b["files"]["K47Five.lean"] and
          c.digest(DATA/"kepler47-axioms.txt") == b["files"]["K47Five.log"]
          == b["files"]["FiveImport.log"], "Kepler-47 import")
    assumptions("kepler47-axioms.txt", ["K47Five.at_table", "K47Five.nearby"],
                "K47", 500, 512)
    year = record("kepler47-crossings-record")
    check(year["counts"] == [49,7,2,1] and year["n"] == 1024 and
          c.digest(DATA/"kepler47-crossings-K47Survey.txt") == year["files"]["K47Survey.lean"]
          and c.digest(DATA/"kepler47-crossings-K47Survey-axioms.txt")
          == year["files"]["K47Survey.log"], "one-year crossings")
    assumptions("kepler47-crossings-K47Survey-axioms.txt",
                ["K47Survey.nearby","K47Survey.epoch","K47Survey.separated"], "K47Survey", 1, 1024)
    boxes = c.read(BASE/"exoplanets/hr8799/stability/basic.json")["boxes"]
    check(len(boxes) == 5, "confinement table size")
    for i, row in enumerate(boxes):
        rho = Fraction(1,10**(14+i))
        check(Fraction(row["radius"]) == rho and row["years_each_direction"] == 10**(6+2*i)
              and Fraction(row["initial_position_AU"]) == 36*rho and
              Fraction(row["minimum_planet_AU"]) > Fraction("11.61999") and
              Fraction(row["minimum_solar_AU"]) > Fraction("13.79999"), "HR 8799 bounds")
    print("PASS  Kepler-47 theorem and assumption logs, HR 8799 comparison table")


if __name__ == "__main__":
    manifest()
    solar()
    numerical()
    planets()
    z = c.estimate(c.measurements())
    print(f"PASS  timing records and costs, {z['cpu_hours']:,.3f} projected CPU-hours")
    print("Record checks only. No trajectory generation or compiled Lean decisions were run.")
