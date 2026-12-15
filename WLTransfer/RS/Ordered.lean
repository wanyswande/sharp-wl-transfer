/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.RS.Defs
public import HomIndist.Basic.Twins
public import Mathlib.Data.Fintype.Perm

/-!
# Homomorphisms into the ordered `(r,S)`-line graph

Every `r`-clique has exactly `r!` orderings, and the ordered `(r,S)`-line graph is the twin blow-up
of `Λ_{r,S}(H)` along `OrdClique.toClique`. Hence
`hom(G, ordRSLineGraph r S H) = (r!) ^ |V(G)| * hom(G, Λ_{r,S}(H))` for every `G`
(Lemmas 4.4 and 5.6 of arXiv:2611.05366v1, with no isolated-vertex restriction).
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist

variable {W : Type*} [DecidableEq W] {r : ℕ} {H : SimpleGraph W}

/-- The orderings of a clique `P` are the bijections `Fin r ≃ P`. -/
noncomputable def orderingsEquiv (P : {P : Finset W // H.IsNClique r P}) :
    {f : OrdClique r H // f.toClique = P} ≃ (Fin r ≃ P.1) where
  toFun f := Equiv.ofBijective
    (fun i => ⟨f.1.1 i, by
      have h : Finset.univ.image f.1.1 = P.1 := congrArg Subtype.val f.2
      rw [← h]
      exact Finset.mem_image_of_mem f.1.1 (Finset.mem_univ i)⟩)
    ⟨fun i j hij => f.1.injective (congrArg Subtype.val hij), fun x => by
      have hx : x.1 ∈ Finset.univ.image f.1.1 := by
        rw [show Finset.univ.image f.1.1 = P.1 from congrArg Subtype.val f.2]
        exact x.2
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun e := ⟨⟨fun i => (e i).1, fun i j hij =>
      P.2.isClique (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))⟩, by
    apply Subtype.ext
    ext x
    simp only [OrdClique.toClique, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  left_inv f := by ext i; rfl
  right_inv e := by ext i; rfl

theorem card_orderings [Fintype W] (P : {P : Finset W // H.IsNClique r P}) :
    Nat.card {f : OrdClique r H // f.toClique = P} = r.factorial := by
  rw [Nat.card_congr (orderingsEquiv P), Nat.card_eq_fintype_card]
  rw [Fintype.card_equiv ((P.1).equivFinOfCardEq P.2.card_eq).symm, Fintype.card_fin]

/-- `hom(G, L̃_{r,S}(H)) = (r!) ^ |V(G)| * hom(G, Λ_{r,S}(H))`. -/
theorem homCount_ordRSLineGraph [Fintype W] {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset ℕ) :
    homCount G (ordRSLineGraph r S H) =
      r.factorial ^ Fintype.card V * homCount G (rsLineGraph r S H) :=
  homCount_twins (π := OrdClique.toClique) (fun f g => ordRSLineGraph_adj_iff f g) _
    card_orderings

end WLTransfer
