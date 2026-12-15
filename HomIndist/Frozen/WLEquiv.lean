/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.HomCount
public import HomIndist.Frozen.TreewidthLE

/-!
# Weisfeiler–Leman equivalence

The authors approved this definition, as part of the main statements that use it, after two
independent audits against the paper.

Source: arXiv:2611.05366v1, Definition 1.2.
-/

@[expose] public section

namespace HomIndist

/-- `H₁ ≡_{WL(k)} H₂` for finite graphs `H₁`, `H₂` (arXiv:2611.05366v1, Definition 1.2):
`hom(G, H₁) = hom(G, H₂)` for every graph `G` of treewidth at most `k`, where `G` ranges over simple
graphs on `[m]`, `m ≥ 0`. The source defines this only for `k ≥ 1`. -/
def WLEquiv (k : ℕ) {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (H₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph V₂) : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)), TreewidthLE G k → homCount G H₁ = homCount G H₂

end HomIndist
