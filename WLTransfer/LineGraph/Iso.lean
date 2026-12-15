/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.UpperBound
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Sym.Sym2

/-!
# The line graph is the `(2, {1})`-line graph

Sending an edge `s(a, b)` to the 2-clique `{a, b}` is an isomorphism `L(H) ≃g Λ_{2,{1}}(H)`: two
distinct 2-sets meet in exactly one vertex iff they meet at all. With the upper bound for
`(r,S)`-line graphs this gives `H₁ ≡_{WL(2k+1)} H₂ ⟹ L(H₁) ≡_{WL(k)} L(H₂)` (Lemma 4.7 of
arXiv:2611.05366v1).
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist

variable {W : Type*} [DecidableEq W] {H : SimpleGraph W}

theorem isNClique_two_toFinset (e : H.edgeSet) : H.IsNClique 2 (e : Sym2 W).toFinset := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.toFinset_mk_eq]
    refine ⟨by rw [Finset.coe_pair]; exact isClique_pair.2 fun _ => he, ?_⟩
    rw [Finset.card_pair (H.ne_of_adj he)]

/-- An edge as a 2-clique. -/
def edgeToClique (e : H.edgeSet) : {P : Finset W // H.IsNClique 2 P} :=
  ⟨(e : Sym2 W).toFinset, isNClique_two_toFinset e⟩

theorem edgeToClique_injective : Function.Injective (edgeToClique (H := H)) := by
  intro e₁ e₂ h
  apply Subtype.ext
  apply Sym2.ext
  intro x
  have := congrArg (fun P : {P : Finset W // H.IsNClique 2 P} => x ∈ P.1) h
  simpa [edgeToClique, Sym2.mem_toFinset] using this

theorem edgeToClique_surjective : Function.Surjective (edgeToClique (H := H)) := by
  rintro ⟨P, hP⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hP.card_eq
  have hadj : H.Adj a b := hP.isClique (by simp) (by simp) hab
  exact ⟨⟨s(a, b), hadj⟩, Subtype.ext Sym2.toFinset_mk_eq⟩

theorem edgeToClique_adj_iff (e₁ e₂ : H.edgeSet) :
    (rsLineGraph 2 {1} H).Adj (edgeToClique e₁) (edgeToClique e₂) ↔ H.lineGraph.Adj e₁ e₂ := by
  simp only [rsLineGraph, Finset.mem_singleton, lineGraph_adj_iff_exists]
  rw [edgeToClique_injective.ne_iff]
  refine and_congr_right fun hne => ?_
  have h₁ := (isNClique_two_toFinset e₁).card_eq
  have h₂ := (isNClique_two_toFinset e₂).card_eq
  simp only [edgeToClique]
  constructor
  · intro hcard
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < ((e₁ : Sym2 W).toFinset ∩
      (e₂ : Sym2 W).toFinset).card)
    rw [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_toFinset] at hv
    exact ⟨v, hv⟩
  · rintro ⟨v, hv₁, hv₂⟩
    have hpos : 0 < ((e₁ : Sym2 W).toFinset ∩ (e₂ : Sym2 W).toFinset).card :=
      Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨Sym2.mem_toFinset.2 hv₁,
        Sym2.mem_toFinset.2 hv₂⟩⟩
    by_contra hne1
    have hs₁ : (e₁ : Sym2 W).toFinset ∩ (e₂ : Sym2 W).toFinset = (e₁ : Sym2 W).toFinset :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hs₂ : (e₁ : Sym2 W).toFinset ∩ (e₂ : Sym2 W).toFinset = (e₂ : Sym2 W).toFinset :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (edgeToClique_injective (Subtype.ext (hs₁.symm.trans hs₂)))

/-- `L(H) ≃g Λ_{2,{1}}(H)`. -/
noncomputable def lineGraphIso : H.lineGraph ≃g rsLineGraph 2 {1} H where
  toEquiv := Equiv.ofBijective edgeToClique ⟨edgeToClique_injective, edgeToClique_surjective⟩
  map_rel_iff' {e₁ e₂} := edgeToClique_adj_iff e₁ e₂

/-- `H₁ ≡_{WL(2k+1)} H₂` implies `L(H₁) ≡_{WL(k)} L(H₂)` (Lemma 4.7). -/
theorem wlEquiv_lineGraph {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    [DecidableEq W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {k : ℕ}
    (hH : WLEquiv (2 * k + 1) H₁ H₂) : WLEquiv k H₁.lineGraph H₂.lineGraph := by
  have h := wlEquiv_rsLineGraph (r := 2) (S := {1}) (by simp)
    (show WLEquiv (2 * (k + 1) - 1) H₁ H₂ by rwa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega])
  exact (wlEquiv_congr_left lineGraphIso).2 ((wlEquiv_congr_right lineGraphIso).2 h)

/-- The upper bound of Theorem 1.3 in the shape of the frozen statements: `t = 2k + 1` belongs to
the set whose least element is `τ_L(k)`. -/
theorem mem_lineGraph_transfer_two_mul_add_one (k : ℕ) :
    1 ≤ 2 * k + 1 ∧ ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv (2 * k + 1) H₁ H₂ → WLEquiv k H₁.lineGraph H₂.lineGraph :=
  ⟨by omega, fun _ _ _ _ h => wlEquiv_lineGraph h⟩

/-- `H₁ ≡_{WL(1)} H₂` implies `L(H₁) ≡_{WL(1)} L(H₂)` (Corollary 4.18). -/
theorem wlEquiv_lineGraph_one {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    [DecidableEq W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hH : WLEquiv 1 H₁ H₂) :
    WLEquiv 1 H₁.lineGraph H₂.lineGraph := by
  have h := wlEquiv_rsLineGraph_one (r := 2) (S := {1}) (by simp) hH
  exact (wlEquiv_congr_left lineGraphIso).2 ((wlEquiv_congr_right lineGraphIso).2 h)

end WLTransfer
