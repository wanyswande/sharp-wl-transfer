/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Treewidth at most `k`

The authors approved this definition, as part of the main statements that use it, after two
independent audits against the paper.

Source: arXiv:2611.05366v1, Definition 2.4.
-/

@[expose] public section

namespace HomIndist

/-- `tw(G) ≤ k` for a finite graph `G` (arXiv:2611.05366v1, Definition 2.4): `G` has a tree
decomposition, indexed by a finite tree `T` with bags `B t`, in which every bag has at most `k + 1`
vertices. -/
def TreewidthLE {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (B : ι → Finset V),
    T.IsTree ∧
    (∀ v, ∃ t, v ∈ B t) ∧
    (∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t) ∧
    (∀ v, (T.induce {t | v ∈ B t}).Connected) ∧
    (∀ t, (B t).card ≤ k + 1)

end HomIndist
