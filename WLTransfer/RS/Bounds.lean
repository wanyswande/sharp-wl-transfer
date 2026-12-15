/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.UpperBound
public import WLTransfer.RS.Ordered
public import HomIndist.Closedness.Treewidth
public import HomIndist.Treewidth.Degeneracy
public import Mathlib.Order.Bounds.Defs

/-!
# Item 1 of Theorem 1.5: `τ_{r,S}(1) = r - 1` and `r - 1 ≤ τ_{r,S}(k) ≤ rk + r - 1`

The upper bounds are `WLTransfer.wlEquiv_rsLineGraph` and `WLTransfer.wlEquiv_rsLineGraph_one`.
For the lower bound, the number of vertices of `Λ_{r,S}(H)` is `hom(K_1, Λ_{r,S}(H))`, and it equals
`hom(K_r, H) / r!`, since homomorphisms from `K_r` are the ordered `r`-cliques. Neuen's theorem for
`K_r`, of treewidth `r - 1`, gives `H₁ ≡_{WL(r-2)} H₂` with different counts of `r`-cliques, and
then
`Λ_{r,S}(H₁) ≢_{WL(k)} Λ_{r,S}(H₂)` for every `k`. This is Corollary 5.18 and Remark 5.19 of
arXiv:2611.05366v1.
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist

section Counting

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Homomorphisms from `K_r` are the ordered `r`-cliques. -/
def homTopEquivOrdClique (r : ℕ) (H : SimpleGraph W) :
    ((⊤ : SimpleGraph (Fin r)) →g H) ≃ OrdClique r H where
  toFun φ := ⟨φ, fun _ _ h => φ.map_rel ((top_adj _ _).2 h)⟩
  invFun f := ⟨f.1, fun {i j} h => f.2 i j ((top_adj i j).1 h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `hom(K_r, H) = r! · #{r-cliques of H}`. -/
theorem homCount_top_eq (r : ℕ) (H : SimpleGraph W) :
    homCount (⊤ : SimpleGraph (Fin r)) H =
      r.factorial * Nat.card {P : Finset W // H.IsNClique r P} := by
  classical
  rw [homCount, Nat.card_congr (homTopEquivOrdClique r H),
    Nat.card_congr (Equiv.sigmaFiberEquiv (OrdClique.toClique (H := H))).symm, Nat.card_sigma]
  simp_rw [card_orderings]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

/-- `hom(K_1, X) = |V(X)|`. -/
theorem homCount_bot_fin_one {U : Type*} [Finite U] (X : SimpleGraph U) :
    homCount (⊥ : SimpleGraph (Fin 1)) X = Nat.card U :=
  Nat.card_congr
    { toFun := fun φ => φ 0
      invFun := fun u => ⟨fun _ => u, fun h => absurd h (by simp)⟩
      left_inv := fun φ => by
        ext i
        rw [Subsingleton.elim i 0]
        rfl
      right_inv := fun _ => rfl }

end Counting

/-- If `r ≥ 3`, `WL(r-2)` equivalence does not transfer to `WL(k)` equivalence of `(r,S)`-line
graphs, for any `k`: the numbers of vertices can differ. -/
theorem exists_not_wlEquiv_rsLineGraph_of_three_le {r : ℕ} (hr : 3 ≤ r) (S : Finset ℕ) (k : ℕ) :
    ∃ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv (r - 2) H₁ H₂ ∧ ¬ WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂) := by
  obtain ⟨n₁, n₂, H₁, H₂, hH, hne⟩ :=
    exists_wlEquiv_homCount_ne_of_not_treewidthLE' (⊤ : SimpleGraph (Fin r))
      (not_treewidthLE_top (k := r - 2) (by omega))
  refine ⟨n₁, n₂, H₁, H₂, hH, fun hΛ => hne ?_⟩
  have h := hΛ 1 ⊥ (treewidthLE_of_card_le _ (by simp))
  rw [homCount_bot_fin_one, homCount_bot_fin_one] at h
  rw [homCount_top_eq, homCount_top_eq, h]

/-- The lower bound `τ_{r,S}(k) ≥ r - 1`. -/
theorem sub_one_mem_lowerBounds_wlTransfer_rsLineGraph (r : ℕ) (S : Finset ℕ) (k : ℕ) :
    r - 1 ∈ lowerBounds {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} := by
  rintro t ⟨ht, htr⟩
  by_contra hlt
  obtain ⟨n₁, n₂, H₁, H₂, hH, hne⟩ :=
    exists_not_wlEquiv_rsLineGraph_of_three_le (r := r) (by omega) S k
  exact hne (htr n₁ n₂ H₁ H₂ (hH.mono (by omega)))

/-- Theorem 1.5, item 1. -/
theorem wlTransfer_rsLineGraph_bounds' (r : ℕ) (hr : 2 ≤ r) (S : Finset ℕ)
    (hS : S ⊆ Finset.range r) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv 1 (rsLineGraph r S H₁) (rsLineGraph r S H₂)} (r - 1) ∧
    ∀ k : ℕ, 1 ≤ k →
      r * k + r - 1 ∈ {t : ℕ | 1 ≤ t ∧
        ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
          WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} ∧
      r - 1 ∈ lowerBounds {t : ℕ | 1 ≤ t ∧
        ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
          WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} := by
  have hrS : r ∉ S := fun h => by simpa using hS h
  refine ⟨⟨⟨by omega, fun _ _ _ _ h => wlEquiv_rsLineGraph_one hrS h⟩,
    sub_one_mem_lowerBounds_wlTransfer_rsLineGraph r S 1⟩, fun k _ => ⟨⟨by omega, ?_⟩,
    sub_one_mem_lowerBounds_wlTransfer_rsLineGraph r S k⟩⟩
  intro _ _ _ _ h
  exact wlEquiv_rsLineGraph hrS (by rwa [Nat.mul_succ])

end WLTransfer
