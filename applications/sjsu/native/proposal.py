"""Commands for building the two independent proposal executables."""
from __future__ import annotations

import os
from pathlib import Path
import shlex

HERE = Path(__file__).resolve().parent


def sources(with_rust):
    names = ["proposal.py", "c/offer.c", "c/offer.h"]
    if with_rust:
        names += ["rust/bridge.c", "rust/variation.rs"]
    return names


def commands(out: Path, program: str, with_rust: bool):
    """Run from HERE. Only the producer of proposal data calls any Rust."""
    main = {"emit": "c/emit.c", "march": "checkpoints/march.c"}[program]
    out = out.resolve()
    exe = str(out / program)
    cc = shlex.split(os.environ.get("CC", "cc")) + ["-std=c11", "-O3", "-Wall", "-Wextra"]
    cc += shlex.split(os.environ.get("GMP_CFLAGS", ""))
    libs = shlex.split(os.environ.get("GMP_LIBS", "-lgmp"))
    if not with_rust:
        return [cc + ["c/offer.c", main, "-o", exe] + libs]

    rustc = shlex.split(os.environ.get("RUSTC", "rustc"))
    lib, obj = str(out / "variation.a"), str(out / (program + ".o"))
    return [
        rustc + ["--edition", "2021", "-C", "opt-level=3", "-C", "codegen-units=1",
                 "-C", "panic=abort", "--crate-type", "staticlib", "rust/variation.rs", "-o", lib],
        cc + ["-Dpropose=rust_propose", "-c", main, "-o", obj],
        cc + ["c/offer.c", "rust/bridge.c", obj, lib, "-o", exe] + libs + ["-lpthread", "-ldl", "-lm"],
    ]
