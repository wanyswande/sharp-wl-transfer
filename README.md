# Sharp Weisfeiler–Leman transfer for intersection graphs of cliques

**Jiacheng Fan** · Independent Researcher

[Read the preprint](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Main theorem in Lean](Dichotomy.lean) · [Independent specification](IndependentSpec.lean)

Given a finite simple graph, make its $r$-cliques the vertices of a new graph. Join distinct cliques if the size of their intersection belongs to $S$. How much Weisfeiler–Leman equivalence of two inputs suffices to guarantee equivalence of their outputs in dimension $k$?

For $r\ge 2$, $k\ge 1$, $U_r=\{0,\ldots,r-1\}$ and $S\subseteq U_r$, the least positive input dimension is

$$
\tau_{r,S}(k)=
\begin{cases}
r-1 & \text{if }k=1\text{ or }S\in\{\varnothing,U_r\},\\
r(k+1)-1 & \text{otherwise}.
\end{cases}
$$

The concrete question about triangles meeting in exactly one vertex has answer **8** at output dimension 2. Input dimension 7 admits a separating pair. The proof establishes existence without listing such an input pair.

## Context and proof

[Kunisky and Sawczuk, Theorem 1.5](https://arxiv.org/pdf/2611.05366v1#page=5) give the general upper and lower bounds and prove equality in several regimes. This work attains the upper bound for every nontrivial intersection rule when $k\ge2$. It uses their definition of WL equivalence by homomorphism counts from graphs of bounded treewidth.

For a nonempty rule excluding zero, let $s=\min S$ and $d=r-s$. Between each pair of terminal blocks, paths of length $L=\lceil r/d\rceil$ introduce $Ld-r$ private vertices per path. The quotient has a large clique that forces all terminal positions to be occupied by its vertices. Counting the remaining vertices then forces every nonzero realization of this quotient to match exactly $s$ positions per edge. All such terms have weight one. Complementation handles a nontrivial rule containing zero.

| What to check | Entry point |
|---|---|
| Test graph and noncancellation | [WLTransferUniversal.lean](WLTransferUniversal.lean), Sections 4–5 of the paper |
| Separation for an arbitrary target | [TargetSeparation.lean](TargetSeparation.lean), [RightProfile.lean](RightProfile.lean) |
| Nontrivial positive rules | [PositiveTransfer.lean](PositiveTransfer.lean) |
| Complementation and endpoints | [ComplementTransfer.lean](ComplementTransfer.lean), [Dichotomy.lean](Dichotomy.lean) |
| Exact least positive dimension | `WLCert.sharp_rs_transfer` in [Dichotomy.lean](Dichotomy.lean) |
| Restatement and witnesses below threshold | `Review.accurate_threshold` and `Review.lower_witness` in [ReviewSolution.lean](ReviewSolution.lean) |

## Check the proof

Use a fresh clone with [Elan](https://github.com/leanprover/elan) and Python 3.11 or later. The toolchain file selects Lean 4.33.1. The Lake manifest pins Mathlib. From the repository root run

```sh
lake exe cache get
python -B build.py
```

The Python script checks the 39 upstream file hashes, compiles all 54 Lean modules in an isolated temporary directory with warnings treated as errors, and inspects 28 axiom reports, including the main theorem and both restatements. It writes `audit.txt` locally. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Use `--jobs 2` for less parallelism. To reuse a matching Mathlib project with cached dependencies, supply `--project /path/to/project`. Use `--lean /path/to/lean` to select the actual toolchain executable. The optional `--replay` flag uses the Lean distribution's own `leanchecker`.

With Lake alone, run `lake build Audit ReviewSolution` after preparing dependencies. [External checking instructions](verification/README.md) explain how to export the proof and verify it with NanoDa, including three negative controls.

The second statement compares a separately written definition with the original and uses the same main proof. The formalization uses the bounded-treewidth definition directly. It does not formalize the equivalence to the tuple refinement algorithm. This is a preprint. Machine checks do not establish priority or replace peer review.

## Building the paper

The figure and bibliography are embedded in [paper/main.tex](paper/main.tex). Run `tectonic main.tex` from the `paper` directory or compile twice with pdfLaTeX.

## Attribution and licenses

The [upstream library](https://github.com/tkunisky/wl-transfer/tree/8899d72f92c8bb5c920b1dda147e8d20d5e1f10e) by Dmitriy Kunisky and Hamilton Sawczuk provides the definitions, expansion, general bounds and underlying graph theory. See [the source manifest](upstream.json), [upstream citation](UPSTREAM-CITATION.cff) and [notices](NOTICE). The 39 imported source files under `HomIndist/` and `WLTransfer/` are unmodified. Please cite the original work when using it.

Generative AI tools, including OpenAI Codex, contributed to the construction, proof development, Lean formalization, verification scripts and manuscript. See Section 7 of the paper for the scope of verification.

The code is licensed under [Apache 2.0](LICENSE). The manuscript, including its LaTeX source and figure, is licensed under [CC BY 4.0](paper/LICENSE.md).
