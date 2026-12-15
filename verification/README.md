# Verify a Lean export with NanoDa

The external check uses the Lean export format and a type checker implemented in Rust. It checks the proof terms through a second implementation. Both checks depend on the same mathematical argument.

## Tools

Use Lean 4.33.1 with the Mathlib revision in the Lake manifest. Prepare the dependencies as in the [main instructions](../README.md). Build the two external tools outside this repository.

* [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) at `15f6055e299ad5b89345e533cc2192f4cc00f659`. Build with `lake +leanprover/lean4:v4.33.1 build lean4export` using the matching Lean toolchain. The exporter's own toolchain file names 4.33.0.
* [NanoDa](https://github.com/robsimmons/nanoda_lib/tree/68d5ca9db226849b41a6fff59d796ff19d0a8840) at `68d5ca9db226849b41a6fff59d796ff19d0a8840`. Build with `cargo build --release --locked`. The executable is `target/release/nanoda_bin`. The local check used Rust 1.91.1.

## Run

Replace the executable paths with the absolute paths on your machine, with `.exe` on Windows. Run from the repository root, with Lean 4.33.1 on PATH. Python 3.11 or later is required.

```sh
python -B build.py --exporter /path/to/lean4export
python -B verification/verify_export.py --check --negative --nanoda /path/to/nanoda_bin
```

The build creates `review.ndjson` in the root. Existing exports are never overwritten. For a new export elsewhere, pass `--output /path/to/fresh/review.ndjson` to the build and `--work /path/to/fresh` to the verifier. Use an existing directory. The verifier without `--check` or `--negative` only checks declaration structure and the three permitted axioms.

The positive test must type-check the complete export. In the negative controls the script substitutes a theorem's statement for its proof in a temporary copy, independently for each of the three selected declarations. A type mismatch and a nonzero exit code from the checker are expected for each altered copy. The outer script exits successfully only if the positive check and all requested controls behave as expected.

The pinned NanoDa pretty-printer may incorrectly group nonconsecutive parameters with equal types. The script reads the raw binder types directly and disables theorem pretty-printing. The original kernel types do not change. The proof dependency closure is checked with only `propext`, `Classical.choice` and `Quot.sound` allowed.
