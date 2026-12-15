/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Combinatorics.EdgeParity
public import HomIndist.Frozen.HomCount
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Cai–Fürer–Immerman graphs

For a finite graph `G` and a set `U` of its vertices, the CFI graph `CFI(G, U)` has a vertex
`(v, S)` for every vertex `v` of `G` and every set `S` of edges at `v` whose size is odd exactly when
`v ∈ U`. Two vertices `(v, S)` and `(u, T)` are adjacent when `uv` is an edge of `G` and `S`, `T`
agree on whether they contain `uv`. This follows Neuen (arXiv:2304.07011v2, §3) and Roberson.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (U : Finset V)

/-- The parity required of a CFI vertex over `v`: `1` if `v ∈ U`, else `0`. -/
def cfiParity (v : V) : ℕ := if v ∈ U then 1 else 0

/-- Vertices of `CFI(G, U)`. -/
def CFIVert : Type _ :=
  {p : V × Finset (Sym2 V) //
    p.2 ⊆ G.edgeFinset.filter (p.1 ∈ ·) ∧ p.2.card % 2 = cfiParity U p.1}

instance : Fintype (CFIVert G U) := by unfold CFIVert; infer_instance
instance : DecidableEq (CFIVert G U) := by unfold CFIVert; infer_instance

/-- The CFI graph `CFI(G, U)`. -/
def cfiGraph : SimpleGraph (CFIVert G U) where
  Adj x y := G.Adj x.1.1 y.1.1 ∧ (s(x.1.1, y.1.1) ∈ x.1.2 ↔ s(x.1.1, y.1.1) ∈ y.1.2)
  symm.symm _ _ h := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.symm⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

/-- The projection `CFI(G, U) → G`. -/
def cfiProj : cfiGraph G U →g G := ⟨fun x => x.1.1, fun h => h.1⟩

end HomIndist
