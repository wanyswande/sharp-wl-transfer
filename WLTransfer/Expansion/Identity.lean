/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.RS.Ordered
public import HomIndist.Combinatorics.Moebius
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pi

/-!
# The gadget expansion of `hom(G, Λ_{r,S}(H))`

For `G` on a finite linearly ordered type `V`, orient each edge `uv` with `u < v`. Assign to each oriented edge `e` a set
`g e ⊆ Fin r × Fin r` of identifications. Let `N_g(H)` (`expCount G H g`) count the assignments of
an ordered `r`-clique `ψ u` of `H` to every vertex `u` such that `ψ u i = ψ v j` for every edge
`e = (u, v)` and every `(i, j) ∈ g e`. Then, if `r ∉ S`,

  `r! ^ |V| * hom(G, Λ_{r,S}(H)) = ∑_g (∏_e μ_S(g e)) * N_g(H)`

where `μ_S` is the Möbius transform of `C ↦ 1[#C ∈ S]`. This is Lemma 3.8 together with Prop 4.3 /
Lemma 5.2 of arXiv:2611.05366v1, in a form that needs no isolated-vertex restriction, no orientation
or transpose-closure argument, and no homomorphism matrices.
-/

@[expose] public section

namespace WLTransfer

open SimpleGraph HomIndist

variable {V : Type} [Fintype V] [LinearOrder V] {r : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

/-- Oriented edges `(u, v)` of `G` with `u < v`. -/
abbrev OEdge (G : SimpleGraph V) := {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2}

/-- The indicator `1[#C ∈ S]`. -/
def indS (S : Finset ℕ) (C : Finset (Fin r × Fin r)) : ℤ := if C.card ∈ S then 1 else 0

/-- `N_g(H)`: ordered-clique assignments in which the pairs `g e` coincide along every edge `e`. -/
noncomputable def expCount (G : SimpleGraph V) (H : SimpleGraph W)
    (g : OEdge G → Finset (Fin r × Fin r)) : ℕ :=
  Nat.card {ψ : V → OrdClique r H // ∀ e : OEdge G, g e ⊆ coinc (ψ e.1.1).1 (ψ e.1.2).1}

variable {S : Finset ℕ} {H : SimpleGraph W}

omit [Fintype W] in
/-- When `r ∉ S`, adjacency in the ordered graph only asks for `#coinc ∈ S`. -/
theorem ordRSLineGraph_adj_iff_card (hrS : r ∉ S) (f g : OrdClique r H) :
    (ordRSLineGraph r S H).Adj f g ↔ (coinc f.1 g.1).card ∈ S := by
  refine ⟨fun h => h.2, fun h => ⟨fun himg => hrS ?_, h⟩⟩
  rw [card_coinc f.injective g.injective, ← himg, Finset.inter_self,
    Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin] at h
  exact h

omit [Fintype W] in
/-- Homomorphisms into the ordered graph are the assignments satisfying the condition on oriented
edges. -/
def homEquivOrd (hrS : r ∉ S) (G : SimpleGraph V) :
    (G →g ordRSLineGraph r S H) ≃
      {ψ : V → OrdClique r H // ∀ e : OEdge G, (coinc (ψ e.1.1).1 (ψ e.1.2).1).card ∈ S} where
  toFun φ := ⟨φ, fun e => (ordRSLineGraph_adj_iff_card hrS _ _).1 (φ.map_rel e.2.2)⟩
  invFun ψ := ⟨ψ.1, fun {u v} huv => by
    rw [ordRSLineGraph_adj_iff_card hrS]
    rcases lt_trichotomy u v with h | h | h
    · exact ψ.2 ⟨(u, v), h, huv⟩
    · exact absurd h (G.ne_of_adj huv)
    · rw [card_coinc_comm (ψ.1 u).injective (ψ.1 v).injective]
      exact ψ.2 ⟨(v, u), h, huv.symm⟩⟩
  left_inv φ := by ext; rfl
  right_inv ψ := rfl

/-- The indicator `1[#C ∈ S]` is the sum of its Möbius transform over the subsets of `C`. -/
theorem indS_eq_sum (S : Finset ℕ) (C : Finset (Fin r × Fin r)) :
    indS S C = ∑ M, if M ⊆ C then moebius (indS S) M else 0 := by
  classical
  rw [← sum_powerset_moebius (indS S) C, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext M
  simp

/-- The gadget expansion of `hom(G, Λ_{r,S}(H))`. -/
theorem expansion (hrS : r ∉ S) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((r.factorial ^ Fintype.card V * homCount G (rsLineGraph r S H) : ℕ) : ℤ) =
      ∑ g : OEdge G → Finset (Fin r × Fin r),
        (∏ e, moebius (indS S) (g e)) * (expCount G H g : ℤ) := by
  classical
  have h1 := homCount_ordRSLineGraph (r := r) (H := H) G S
  rw [← h1, homCount, Nat.card_congr (homEquivOrd hrS G), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  -- the count is a sum of products of indicators
  have hcount : ((Finset.univ.filter fun ψ : V → OrdClique r H =>
        ∀ e : OEdge G, (coinc (ψ e.1.1).1 (ψ e.1.2).1).card ∈ S).card : ℤ) =
      ∑ ψ : V → OrdClique r H, ∏ e : OEdge G, indS S (coinc (ψ e.1.1).1 (ψ e.1.2).1) := by
    simp only [indS, Fintype.prod_boole, Finset.sum_boole]
  rw [hcount]
  simp_rw [indS_eq_sum S, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [Fintype.prod_ite_zero]
  have hite : ∀ ψ : V → OrdClique r H,
      (if ∀ e : OEdge G, g e ⊆ coinc (ψ e.1.1).1 (ψ e.1.2).1 then
        ∏ e, moebius (indS S) (g e) else 0) =
      (∏ e, moebius (indS S) (g e)) *
        (if ∀ e : OEdge G, g e ⊆ coinc (ψ e.1.1).1 (ψ e.1.2).1 then 1 else 0) := by
    intro ψ
    split_ifs <;> simp
  simp_rw [hite, ← Finset.mul_sum, Finset.sum_boole]
  congr 1
  rw [expCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

end WLTransfer
