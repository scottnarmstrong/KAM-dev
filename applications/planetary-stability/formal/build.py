#!/usr/bin/env python3
"""Build a single opt-in Lean application one module at a time.

Use a separate build directory in this application. No root lake build,
download, cluster submission, numerical integration or native proof runs here.
The evaluator library is compiled from its Lean definitions.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess as sp
import sys
import time

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
BUILD = HERE / "build"
VERSION = "4.35.0"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
SS = BUILD / "million"
K = BUILD / "k47"
OPTIONS = ["-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
COMMON = """Basic Shared Read Path Digits Speed Symmetric Narrow Route Coupled
Mask Bits Spread Dense Frames Tidal Raw Bulk""".split()
SOLAR = (["SS9.JoinTest"] + ["SS9L."+n for n in
         ["LogOrder", "Packed", "PackedWitness", "Step0", *COMMON,
          "Robust", "SizeRead", "SizePath"]])
BINARY = (["K47."+n for n in "LogOrder JoinTest Packed PackedWitness Step0".split()]
          + ["K47N."+n for n in COMMON])
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", re.M)


def check(test, why):
    if not test:
        raise ValueError(why)


def sha(f):
    with f.open("rb") as h:
        return hashlib.file_digest(h, "sha256").hexdigest()


def write(path, data):
    if not path.is_file() or path.read_bytes() != data:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def inventory(group):
    # Each source root has its own output. The pinned evidence tools use these same paths.
    roots = [(HERE, BUILD, "SS9/*.lean"), (HERE, SS/"objects", "SS9L/*.lean")]
    if group == "pilots":
        roots += [(HERE/"million/pilots", SS/"tests", "*.lean"),
                  (PROJECT/"million/kit", SS/"tests", "Annual.lean")]
    if group == "kepler":
        roots = [(HERE, K/"objects", "K47*/*.lean"), (HERE/"k47", K/"extras", "*.lean"),
                 (HERE/"k47", K/"extras", "Turn/*.lean")]
    modules = {}
    for folder, out, pattern in roots:
        for f in sorted(folder.glob(pattern)):
            rel = f.relative_to(folder)
            name = ".".join(rel.with_suffix("").parts)
            check(name not in modules, f"duplicate module {name}")
            modules[name] = (folder, out, rel)
    deps = {}
    for name, (folder, _, rel) in modules.items():
        local = []
        for mod in IMPORT.findall((folder/rel).read_text()):
            if mod.split(".")[0] in ("Mathlib", "Init", "Std", "Lean", "Qq", "Batteries"):
                continue
            check(mod in modules, f"{name} needs {mod}")
            local.append(mod)
        deps[name] = list(dict.fromkeys(local))
    return modules, deps


def plan(modules, deps, names):
    order = []
    visiting = set()

    def visit(name):
        check(name in modules, f"unknown Lean target {name}")
        if name in order:
            return
        check(name not in visiting, f"cycle through {name}")
        visiting.add(name)
        for k in deps[name]:
            visit(k)
        visiting.remove(name)
        order.append(name)

    for name in names or modules:
        visit(name)
    return order


def configure(modules):
    pkg = Path(os.environ.get("SS9_PACKAGES", HERE/".lake/packages")).resolve()
    check((pkg/"mathlib").is_dir(), "set SS9_PACKAGES to the pinned .lake/packages directory")
    rev = sp.check_output(["git", "-C", pkg/"mathlib", "rev-parse", "HEAD"], text=True).strip()
    check(rev == MATHLIB, "unexpected Mathlib revision")
    # Annual.lean lives in the distributable kit, outside formal/.
    # Keep one pinned elan toolchain when changing the working directory.
    os.environ["ELAN_TOOLCHAIN"] = (HERE/"lean-toolchain").read_text().strip()
    version = sp.check_output(["lean", "--version"], text=True).strip()
    check(version.startswith("Lean (version "+VERSION+","), "unexpected Lean toolchain")
    check((pkg/"mathlib/.lake/build/lib/lean/Mathlib").is_dir(), "install the Mathlib cache")
    env = [str(x) for x in dict.fromkeys(out for _,out,_ in modules.values())]
    env += [str(x) for x in sorted(pkg.glob("*/.lake/build/lib/lean"))]
    os.environ.update(LEAN_PATH=os.pathsep.join(env), LEAN_NUM_THREADS="1",
                      SS9_PACKAGES=str(pkg))
    print(version, f"Mathlib {rev}", flush=True)
    return version


def compile_one(name, paths, native, key, force):
    folder, out, rel = paths
    src = folder/rel
    obj = out/rel.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    work = BUILD/"checks"/name
    work.mkdir(parents=True,exist_ok=True)
    record = work/"record.json"
    target = obj.with_suffix(".c")
    if native:
        base = K if name in BINARY or name == "Turn.Code" else SS
        target = (K/"extras" if name == "Turn.Code" else base/"ir")/rel.with_suffix(".c").name
        target.parent.mkdir(parents=True, exist_ok=True)

    def products():
        all_files = [obj, obj.with_suffix(".ir"), obj.with_suffix(".olean.private"),
                     obj.with_suffix(".olean.server"), obj.with_suffix(".ir.sig")]
        if native:
            all_files.extend([target, target.with_suffix(".o")])
        return {str(f.relative_to(BUILD)):sha(f) for f in all_files if f.is_file()}

    if not force and record.is_file() and obj.is_file():
        last = json.loads(record.read_text())
        if key == last["input"] and last["products"] == products():
            print(f"Current {name}", flush=True)
            return sha(record)
    record.unlink(missing_ok=True)
    t = time.monotonic()
    cmd = ["lean", *OPTIONS, "-o", obj]
    if native:
        cmd.extend(["-c", target])
    cmd.append(rel)
    with (work/"lean.log").open("w") as log:
        proc = sp.run(cmd, cwd=folder, stdout=log, stderr=sp.STDOUT)
    diagnostic = (work/"lean.log").read_text()
    if diagnostic:
        print(diagnostic[:5000], flush=True)
    check(proc.returncode == 0 and not diagnostic.strip(), f"inspect {work/'lean.log'}")
    if native:
        sp.run(["leanc", "-O3", "-fPIC", "-DLEAN_EXPORTING", "-c", target,
                "-o", target.with_suffix(".o")], check=True)
    record.write_text(json.dumps(dict(input=key,products=products()),sort_keys=True,indent=2)+"\n")
    print(f"Checked {name} ({time.monotonic()-t:.1f} s)", flush=True)
    return sha(record)


def library(directory, name, objects):
    output = directory/name
    temp = output.with_suffix(".so.new")
    sp.run(["leanc","-shared","-o",temp,*objects],check=True)
    temp.replace(output)
    print("Lean evaluator",output.relative_to(HERE),sha(output),flush=True)


def link(group, modules):
    if group == "pilots":
        return
    if group == "solar":
        source = [SS/"ir"/(mod.split(".")[-1]+".o") for mod in SOLAR]
        library(SS, "libMillion.so", source)
        return
    source = [K/"ir"/(mod.split(".")[-1]+".o") for mod in BINARY]
    library(K, "libK47Check.so", source)
    library(K/"extras", "libK47Turn.so", source+[K/"extras/Code.o"])
    with (K/"library.sha256").open("w") as out:
        for item in [Path(m.replace(".","/")+".lean") for m in BINARY]+[Path("libK47Check.so")]:
            print(sha(K/item)," "+str(item),file=out)
    with (K/"extras/lib.sha256").open("w") as out:
        for f in (HERE/"k47/Turn/Code.lean",K/"extras/libK47Turn.so"):
            print(sha(f)," "+str(f.relative_to(HERE)),file=out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=["solar", "kepler", "pilots"])
    parser.add_argument("modules", nargs="*", help="limit to these modules and their imports")
    parser.add_argument("--force",action="store_true",help="recheck all selected modules")
    parser.add_argument("--plan",action="store_true",help="only list the modules in dependency order")
    parser.add_argument("--keep-going",action="store_true",help="also report unrelated failures")
    args = parser.parse_args()
    os.chdir(HERE)
    os.umask(0o077)
    modules, deps = inventory(args.group)
    order = plan(modules,deps,args.modules)
    if args.plan:
        print("\n".join(order))
        print(len(order),"modules")
        return
    version = configure(modules)
    native = set(SOLAR if args.group != "kepler" else BINARY+["Turn.Code"])
    marker = dict(builder=sha(Path(__file__)),toolchain=version,mathlib=MATHLIB)
    records,errors,skipped = {},[],[]
    for name in order:
        folder, out, rel = modules[name]
        if any(m not in records for m in deps[name]):
            skipped.append(name)
            continue
        direct = {m:records[m] for m in deps[name]}
        key = dict(**marker,source=sha(folder/rel),imports=direct,code=name in native)
        # Keep the relative source paths expected by the immutable proof archives.
        if name.startswith("SS9L."):
            write(SS/rel, (folder/rel).read_bytes())
        if name.startswith(("K47.","K47N.")):
            write(K/rel, (folder/rel).read_bytes())
        try:
            records[name] = compile_one(name, modules[name], name in native, key, args.force)
        except (ValueError,sp.CalledProcessError) as e:
            if not args.keep_going:
                raise
            print(name,e,flush=True)
            errors.append(name)
    if errors:
        sys.exit(f"Failed {errors}, blocked {len(skipped)} dependent modules")
    if not args.modules:
        link(args.group,modules)
    print(f"Passed {len(order)} modules in {args.group}",flush=True)


if __name__ == "__main__":
    main()
