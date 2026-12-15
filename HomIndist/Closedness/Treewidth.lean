/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.CFI.StaticLift
public import HomIndist.Frozen.WLEquiv
public import HomIndist.Basic.HomCount
public import HomIndist.Treewidth.Duality

/-!
# Bounded treewidth is homomorphism-distinguishing closed, given a haven

If `F` has a haven of order `k + 2`, the CFI graphs `CFI(F, {u₀})` and `CFI(F, ∅)` are
`WL(k)`-equivalent (every homomorphism from a graph of treewidth at most `k` lifts to the twisted
graph) but `F` distinguishes them (the identity of `F` does not lift). With the Seymour–Thomas
theorem that treewidth greater than `k` gives a haven of order `k + 2`, this is Neuen's theorem
(arXiv:2304.07011v2, Theorem 1.2): for `k ≥ 1`, graphs of treewidth at most `k` form a
homomorphism-distinguishing closed class.
-/

public section

namespace HomIndist

open SimpleGraph

/-- A graph with a haven of order `k + 2` distinguishes two `WL(k)`-equivalent graphs. -/
theorem exists_wlEquiv_homCount_ne_of_haven {m : ℕ} (F : SimpleGraph (Fin m)) {k : ℕ}
    (h : Haven F k) :
    ∃ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv k H₁ H₂ ∧ homCount F H₁ ≠ homCount F H₂ := by
  classical
  obtain ⟨u₀, hu₀⟩ := h.nonempty (X := ∅) (by simp)
  let X₁ := cfiGraph F {u₀}
  let X₀ := cfiGraph F ∅
  let e₁ := Fintype.equivFin (CFIVert F {u₀})
  let e₀ := Fintype.equivFin (CFIVert F ∅)
  refine ⟨_, _, X₁.map e₁.toEmbedding, X₀.map e₀.toEmbedding, ?_, ?_⟩
  · intro m' G' hG'
    rw [treewidthLE_iff] at hG'
    obtain ⟨ι, hι, T, B, hd⟩ := hG'
    have heq : homCount G' X₁ = homCount G' X₀ :=
      homCount_cfiGraph_eq {u₀} fun φ => h.nonempty_lifts hd φ hu₀
    exact (homCount_congr_right G' (Iso.map e₁ X₁)).symm.trans
      (heq.trans (homCount_congr_right G' (Iso.map e₀ X₀)))
  · intro hne
    have hlt : homCount F X₁ < homCount F X₀ :=
      homCount_cfiGraph_lt (U := {u₀}) (by simp)
    rw [homCount_congr_right F (Iso.map e₁ X₁), homCount_congr_right F (Iso.map e₀ X₀)] at hlt
    exact (ne_of_lt hlt) hne

/-- **Neuen's theorem** (arXiv:2304.07011v2, Theorem 1.2), for every `k`: a graph `F` of treewidth
greater than `k` distinguishes two `WL(k)`-equivalent graphs, so graphs of treewidth at most `k`
form a homomorphism-distinguishing closed class. -/
theorem exists_wlEquiv_homCount_ne_of_not_treewidthLE' {m k : ℕ} (F : SimpleGraph (Fin m))
    (hF : ¬ TreewidthLE F k) :
    ∃ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv k H₁ H₂ ∧ homCount F H₁ ≠ homCount F H₂ :=
  exists_wlEquiv_homCount_ne_of_haven F (nonempty_haven_of_not_treewidthLE hF).some

end HomIndist
