/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Basic

/-!
# Parity of degrees in edge sets

For a finite set `D` of (unordered) edges, `degIn D v` is the number of edges of `D` at `v` and
`oddSet D` is the set of vertices of odd degree in `D`. Odd sets add under symmetric difference, and
the edge set of a trail from `u` to `v` has odd set `{u} ∆ {v}`. These are the bookkeeping facts
behind moving a twist along a path in a CFI graph.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph
open scoped symmDiff

variable {α : Type*} [DecidableEq α]

theorem card_symmDiff_add_two_mul_card_inter (A B : Finset α) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ : A ∆ B = (A ∪ B) \ (A ∩ B) := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have h₃ := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_union : A ∩ B ⊆ A ∪ B)
  rw [h₂]
  omega

theorem card_symmDiff_mod_two (A B : Finset α) :
    (A ∆ B).card % 2 = (A.card + B.card) % 2 := by
  have := card_symmDiff_add_two_mul_card_inter A B
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of edges of `D` at `v`. -/
def degIn (D : Finset (Sym2 V)) (v : V) : ℕ := (D.filter (v ∈ ·)).card

/-- The vertices of odd degree in the edge set `D`. -/
def oddSet (D : Finset (Sym2 V)) : Finset V := Finset.univ.filter fun v => degIn D v % 2 = 1

theorem mem_oddSet {D : Finset (Sym2 V)} {v : V} : v ∈ oddSet D ↔ degIn D v % 2 = 1 := by
  simp [oddSet]

omit [Fintype V] in
theorem degIn_symmDiff_mod_two (A B : Finset (Sym2 V)) (v : V) :
    degIn (A ∆ B) v % 2 = (degIn A v + degIn B v) % 2 := by
  unfold degIn
  have : (A ∆ B).filter (v ∈ ·) = A.filter (v ∈ ·) ∆ B.filter (v ∈ ·) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [this]
  exact card_symmDiff_mod_two _ _

theorem oddSet_symmDiff (A B : Finset (Sym2 V)) : oddSet (A ∆ B) = oddSet A ∆ oddSet B := by
  ext v
  have := degIn_symmDiff_mod_two A B v
  simp only [mem_oddSet, Finset.mem_symmDiff]
  omega

/-- The edge set of a trail from `u` to `v` has odd vertices exactly `{u} ∆ {v}`. -/
theorem oddSet_edges_of_isTrail {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail) : oddSet p.edges.toFinset = {u} ∆ {v} := by
  ext x
  have hdeg : degIn p.edges.toFinset x = p.edges.countP (fun e => x ∈ e) := by
    unfold degIn
    rw [show p.edges.toFinset.filter (x ∈ ·) =
        (p.edges.filter (fun e => decide (x ∈ e))).toFinset by ext; simp,
      List.toFinset_card_of_nodup (hp.edges_nodup.filter _), List.countP_eq_length_filter]
  have heven := hp.even_countP_edges_iff x
  rw [mem_oddSet, hdeg, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_singleton,
    ← Nat.odd_iff, ← Nat.not_even_iff_odd, heven]
  rcases eq_or_ne x u with rfl | hu <;> rcases eq_or_ne x v with rfl | hv <;> simp_all
  exact fun h => hu h.symm

end HomIndist
