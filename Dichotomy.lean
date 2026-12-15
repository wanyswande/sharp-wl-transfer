import PositiveTransfer
import ComplementTransfer

namespace WLCert
open SimpleGraph HomIndist WLTransfer Finset

theorem rs_compl {W : Type} [DecidableEq W] (r : ℕ) (S : Finset ℕ) (H : SimpleGraph W) :
    (rsLineGraph r S H)ᶜ = rsLineGraph r (range r \ S) H := by
  ext P Q
  rw [compl_adj]
  change (P ≠ Q ∧ ¬ (P ≠ Q ∧ (P.val ∩ Q.val).card ∈ S)) ↔
    P ≠ Q ∧ (P.val ∩ Q.val).card ∈ range r \ S
  by_cases hne : P = Q
  · simp [hne]
  have hlt : (P.val ∩ Q.val).card < r := by
    by_contra h
    have he : P.val ∩ Q.val = P.val := eq_of_subset_of_card_le inter_subset_left
      (by rw [P.property.card_eq]; omega)
    have he' : P.val ∩ Q.val = Q.val := eq_of_subset_of_card_le inter_subset_right
      (by rw [Q.property.card_eq]; omega)
    exact hne (Subtype.ext (he.symm.trans he'))
  simp [hne,hlt]

theorem compl_dimensions {r k : ℕ} {S : Finset ℕ} :
    dimensions r S k ⊆ dimensions r (range r \ S) k := by
  rintro t ⟨ht,htr⟩
  refine ⟨ht,fun n₁ n₂ H₁ H₂ h => ?_⟩
  rw [← rs_compl,← rs_compl]
  exact wl_complement (htr n₁ n₂ H₁ H₂ h)

/-- Exact transfer for all nonempty proper sets of allowed intersection sizes. -/
theorem exact_nontrivial {r k : ℕ} {S : Finset ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hS : S ⊆ range r) (hne : S.Nonempty) (hp : S ≠ range r) :
    IsLeast (dimensions r S k) (r * k + r - 1) := by
  by_cases h0 : 0 ∈ S
  · have ht : (range r \ S).Nonempty := by
      by_contra hn
      have sub : range r ⊆ S := by
        intro i hi
        by_contra hni
        exact hn ⟨i,mem_sdiff.mpr ⟨hi,hni⟩⟩
      exact hp (Subset.antisymm hS sub)
    have ht0 : 0 ∉ range r \ S := fun h => (mem_sdiff.mp h).2 h0
    have hl := exact_positive hr hk sdiff_subset ht ht0
    exact ⟨((wlTransfer_rsLineGraph_bounds' r hr S hS).2 k (by omega)).1,
      fun _ h => hl.2 (compl_dimensions h)⟩
  · exact exact_positive hr hk hS hne h0

theorem exact_empty {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    IsLeast (dimensions r ∅ k) (r - 1) := by
  classical
  have b := wlTransfer_rsLineGraph_bounds' r hr ∅ (empty_subset _)
  refine ⟨⟨by omega, ?_⟩, (b.2 k hk).2⟩
  intro n₁ n₂ H₁ H₂ h
  have e := b.1.1.2 n₁ n₂ H₁ H₂ h
  have hs := e 1 ⊥ (treewidthLE_of_card_le _ (by simp))
  rw [homCount_bot_fin_one, homCount_bot_fin_one, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hs
  let f := Fintype.equivOfCardEq hs
  apply WLEquiv.of_iso
  refine ⟨f, ?_⟩
  intro x y
  simp [rsLineGraph]

/-- The full dichotomy, in the original provider's target types.
No abstract coefficient, closure, decomposition or WL hypothesis remains. -/
theorem sharp_rs_transfer (r : ℕ) (hr : 2 ≤ r) (S : Finset ℕ)
    (hS : S ⊆ range r) (k : ℕ) (hk : 1 ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)}
      (if k = 1 ∨ S = ∅ ∨ S = range r then r - 1 else r * k + r - 1) := by
  by_cases he : k = 1 ∨ S = ∅ ∨ S = range r
  · rw [if_pos he]
    rcases he with rfl | rfl | rfl
    · exact (wlTransfer_rsLineGraph_bounds' r hr S hS).1
    · exact exact_empty hr hk
    · have hem := (exact_empty hr hk).1
      have hcomp := compl_dimensions hem
      rw [sdiff_empty] at hcomp
      exact ⟨hcomp, ((wlTransfer_rsLineGraph_bounds' r hr (range r) hS).2 k hk).2⟩
  · rw [if_neg he]
    push Not at he
    exact exact_nontrivial hr (by omega) hS he.2.1 he.2.2

end WLCert
