/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The `(r,S)`-line graph

The authors approved this definition, as part of the main statements that use it, after two
independent audits against the paper.

Source: arXiv:2611.05366v1, Definition 1.4.
-/

@[expose] public section

namespace WLTransfer

/-- The `(r,S)`-line graph `Λ_{r,S}(H)` (arXiv:2611.05366v1, Definition 1.4): its vertices are the
`r`-cliques of `H`, and two cliques `P`, `Q` are adjacent when `|P ∩ Q| ∈ S`. The paper takes
`S ⊆ {0, …, r - 1}`, so that `P ≠ Q` for adjacent cliques; here `P ≠ Q` is part of the adjacency, so
that the graph is loopless for every `S`. -/
def rsLineGraph {W : Type*} (r : ℕ) (S : Finset ℕ) [DecidableEq W] (H : SimpleGraph W) :
    SimpleGraph {P : Finset W // H.IsNClique r P} where
  Adj P Q := P ≠ Q ∧ (P.1 ∩ Q.1).card ∈ S
  symm.symm P Q h := ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
  loopless.irrefl P h := h.1 rfl

end WLTransfer
