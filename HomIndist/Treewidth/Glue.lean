/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Treewidth.Partial
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Gluing partial decompositions

Two trees joined by one edge form a tree. Two partial decompositions of `G[P₁]` and `G[P₂]`, where
every edge of `G` lies in `P₁` or in `P₂`, glue along an edge between nodes whose bags are small and
contain `P₁ ∩ P₂`. The flaps of the result are flaps of the two pieces.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph

variable {ι κ : Type*}

/-- Two finite trees joined by an edge form a tree. -/
theorem isTree_sum_sup_edge [Finite ι] [Finite κ] {T₁ : SimpleGraph ι} {T₂ : SimpleGraph κ}
    (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (x : ι) (y : κ) :
    ((T₁ ⊕g T₂) ⊔ edge (Sum.inl x) (Sum.inr y)).IsTree := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [isTree_iff_connected_and_card] at h₁ h₂ ⊢
  refine ⟨h₁.1.sum_sup_edge h₂.1, ?_⟩
  have hsum : Nat.card (T₁ ⊕g T₂).edgeSet = Nat.card T₁.edgeSet + Nat.card T₂.edgeSet := by
    rw [Nat.card_congr edgeSetSumEquiv, Nat.card_sum]
  have hne : (Sum.inl x : ι ⊕ κ) ≠ Sum.inr y := Sum.inl_ne_inr
  have hdisj : Disjoint (T₁ ⊕g T₂).edgeSet (edge (Sum.inl x) (Sum.inr y)).edgeSet := by
    rw [edgeSet_edge_of_ne hne, Set.disjoint_singleton_right, mem_edgeSet]
    simp
  rw [edgeSet_sup, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj, edgeSet_edge_of_ne hne,
    Set.ncard_singleton, ← Nat.card_coe_set_eq, hsum, Nat.card_sum]
  omega

/-- A graph homomorphism maps a connected induced subgraph onto a connected induced subgraph. -/
theorem connected_induce_image {T : SimpleGraph ι} {T' : SimpleGraph κ} (f : T →g T')
    {A : Set ι} (hA : (T.induce A).Connected) : (T'.induce (f '' A)).Connected := by
  let g : T.induce A →g T'.induce (f '' A) :=
    ⟨fun a => ⟨f a, a, a.2, rfl⟩, fun {a b} h => by simpa using f.map_rel h⟩
  refine hA.map g fun b => ?_
  obtain ⟨_, a, ha, rfl⟩ := b
  exact ⟨⟨a, ha⟩, rfl⟩

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- **Gluing partial decompositions.** -/
theorem IsPartialDecomp.glue [Finite ι] [Finite κ] {T₁ : SimpleGraph ι} {T₂ : SimpleGraph κ}
    {W₁ : ι → Finset V} {W₂ : κ → Finset V} {P₁ P₂ : Set V}
    (h₁ : IsPartialDecomp G P₁ T₁ W₁ k) (h₂ : IsPartialDecomp G P₂ T₂ W₂ k) {x : ι} {y : κ}
    (hx : P₁ ∩ P₂ ⊆ ↑(W₁ x)) (hy : P₁ ∩ P₂ ⊆ ↑(W₂ y)) (hxk : (W₁ x).card ≤ k + 1)
    (hyk : (W₂ y).card ≤ k + 1)
    (hadj : ∀ u v, G.Adj u v → (u ∈ P₁ ∧ v ∈ P₁) ∨ (u ∈ P₂ ∧ v ∈ P₂)) :
    IsPartialDecomp G (P₁ ∪ P₂) ((T₁ ⊕g T₂) ⊔ edge (Sum.inl x) (Sum.inr y)) (Sum.elim W₁ W₂) k ∧
      ∀ t Z, IsFlapAt ((T₁ ⊕g T₂) ⊔ edge (Sum.inl x) (Sum.inr y)) (Sum.elim W₁ W₂) k t Z →
        (∃ t₁, t = Sum.inl t₁ ∧ IsFlapAt T₁ W₁ k t₁ Z) ∨
          (∃ t₂, t = Sum.inr t₂ ∧ IsFlapAt T₂ W₂ k t₂ Z) := by
  set H := (T₁ ⊕g T₂) ⊔ edge (Sum.inl x) (Sum.inr y) with hH
  have hll : ∀ a b, H.Adj (Sum.inl a) (Sum.inl b) ↔ T₁.Adj a b := fun a b => by
    simp [hH, edge_adj]
  have hrr : ∀ a b, H.Adj (Sum.inr a) (Sum.inr b) ↔ T₂.Adj a b := fun a b => by
    simp [hH, edge_adj]
  have hlr : ∀ a b, H.Adj (Sum.inl a) (Sum.inr b) ↔ a = x ∧ b = y := fun a b => by
    simp [hH, edge_adj]
  have hrl : ∀ a b, H.Adj (Sum.inr b) (Sum.inl a) ↔ a = x ∧ b = y := fun a b => by
    simp [hH, edge_adj, and_comm]
  let f₁ : T₁ →g H := ⟨Sum.inl, fun h => (hll _ _).2 h⟩
  let f₂ : T₂ →g H := ⟨Sum.inr, fun h => (hrr _ _).2 h⟩
  -- big leaves of either side keep their neighbourhoods
  have hbig₁ : ∀ t₁ s, k + 1 < (W₁ t₁).card → H.Adj (Sum.inl t₁) s → ∃ s₁, s = Sum.inl s₁ ∧
      T₁.Adj t₁ s₁ := by
    intro t₁ s hbig hs
    rcases s with s₁ | s₂
    · exact ⟨s₁, rfl, (hll _ _).1 hs⟩
    · obtain ⟨rfl, -⟩ := (hlr _ _).1 hs
      omega
  have hbig₂ : ∀ t₂ s, k + 1 < (W₂ t₂).card → H.Adj (Sum.inr t₂) s → ∃ s₂, s = Sum.inr s₂ ∧
      T₂.Adj t₂ s₂ := by
    intro t₂ s hbig hs
    rcases s with s₁ | s₂
    · obtain ⟨-, rfl⟩ := (hrl _ _).1 hs
      omega
    · exact ⟨s₂, rfl, (hrr _ _).1 hs⟩
  refine ⟨⟨isTree_sum_sup_edge h₁.isTree h₂.isTree x y, fun t v hv => ?_, fun v hv => ?_,
    fun u v hu hv huv => ?_, fun v hv => ?_, fun t ht => ?_⟩, fun t Z hZ => ?_⟩
  · rcases t with t₁ | t₂
    · exact Or.inl (h₁.subset t₁ v hv)
    · exact Or.inr (h₂.subset t₂ v hv)
  · rcases hv with hv | hv
    · obtain ⟨t, ht⟩ := h₁.mem_bag v hv
      exact ⟨Sum.inl t, ht⟩
    · obtain ⟨t, ht⟩ := h₂.mem_bag v hv
      exact ⟨Sum.inr t, ht⟩
  · rcases hadj u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain ⟨t, hut, hvt⟩ := h₁.adj_mem_bag u v hu hv huv
      exact ⟨Sum.inl t, hut, hvt⟩
    · obtain ⟨t, hut, hvt⟩ := h₂.adj_mem_bag u v hu hv huv
      exact ⟨Sum.inr t, hut, hvt⟩
  · have hset : {t | v ∈ Sum.elim W₁ W₂ t} =
        f₁ '' {t | v ∈ W₁ t} ∪ f₂ '' {t | v ∈ W₂ t} := by
      ext t
      rcases t with t₁ | t₂ <;> simp [f₁, f₂]
    rw [hset]
    by_cases hv₁ : v ∈ P₁ <;> by_cases hv₂ : v ∈ P₂
    · exact connected_induce_union (connected_induce_image f₁ (h₁.connected v hv₁)).preconnected
        (connected_induce_image f₂ (h₂.connected v hv₂)).preconnected
        ⟨x, hx ⟨hv₁, hv₂⟩, rfl⟩ ⟨y, hy ⟨hv₁, hv₂⟩, rfl⟩ ((hlr x y).2 ⟨rfl, rfl⟩)
    · have : {t | v ∈ W₂ t} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hv₂ (h₂.subset t v h)
      rw [this, Set.image_empty, Set.union_empty]
      exact connected_induce_image f₁ (h₁.connected v hv₁)
    · have : {t | v ∈ W₁ t} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hv₁ (h₁.subset t v h)
      rw [this, Set.image_empty, Set.empty_union]
      exact connected_induce_image f₂ (h₂.connected v hv₂)
    · exact absurd hv (by simp [hv₁, hv₂])
  · rcases t with t₁ | t₂
    · obtain ⟨u, htu, hleaf, hu⟩ := h₁.big t₁ ht
      refine ⟨Sum.inl u, (hll _ _).2 htu, fun s hs => ?_, hu⟩
      obtain ⟨s₁, rfl, hs₁⟩ := hbig₁ t₁ s ht hs
      rw [hleaf s₁ hs₁]
    · obtain ⟨u, htu, hleaf, hu⟩ := h₂.big t₂ ht
      refine ⟨Sum.inr u, (hrr _ _).2 htu, fun s hs => ?_, hu⟩
      obtain ⟨s₂, rfl, hs₂⟩ := hbig₂ t₂ s ht hs
      rw [hleaf s₂ hs₂]
  · obtain ⟨hbig, u, htu, rfl⟩ := hZ
    rcases t with t₁ | t₂
    · obtain ⟨u₁, rfl, hu₁⟩ := hbig₁ t₁ u hbig htu
      exact Or.inl ⟨t₁, rfl, hbig, u₁, hu₁, rfl⟩
    · obtain ⟨u₂, rfl, hu₂⟩ := hbig₂ t₂ u hbig htu
      exact Or.inr ⟨t₂, rfl, hbig, u₂, hu₂, rfl⟩

end HomIndist
