/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Homomorphism counts

The authors approved this definition, as part of the main statements that use it, after two
independent audits against the paper.

Source: arXiv:2611.05366v1, Definition 1.2 and §2.3.
-/

@[expose] public section

namespace HomIndist

/-- `hom(G, H)`: the number of graph homomorphisms from the finite graph `G` to the finite graph
`H` (arXiv:2611.05366v1, Definition 1.2 and §2.3). -/
noncomputable def homCount {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) : ℕ :=
  Nat.card (G →g H)

end HomIndist
