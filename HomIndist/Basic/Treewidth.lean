/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.TreewidthLE

/-!
# Basic API for tree decompositions

`IsTreeDecomp G T B k` bundles the five conditions in the body of `TreewidthLE`, so that proofs can
name a decomposition. We show that `TreewidthLE` is monotone in `k`, is invariant under graph
isomorphism, and holds whenever `G` has at most `k + 1` vertices.
-/

public section

namespace HomIndist

open SimpleGraph

variable {V V' ι : Type*}

/-- `(T, B)` is a tree decomposition of `G` whose bags have at most `k + 1` vertices. -/
structure IsTreeDecomp (G : SimpleGraph V) (T : SimpleGraph ι) (B : ι → Finset V) (k : ℕ) :
    Prop where
  isTree : T.IsTree
  mem_bag : ∀ v, ∃ t, v ∈ B t
  adj_mem_bag : ∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t
  connected : ∀ v, (T.induce {t | v ∈ B t}).Connected
  card_le : ∀ t, (B t).card ≤ k + 1

theorem treewidthLE_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    TreewidthLE G k ↔
      ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (B : ι → Finset V), IsTreeDecomp G T B k := by
  constructor
  · rintro ⟨ι, hι, T, B, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨ι, hι, T, B, ⟨h₁, h₂, h₃, h₄, h₅⟩⟩
  · rintro ⟨ι, hι, T, B, ⟨h₁, h₂, h₃, h₄, h₅⟩⟩
    exact ⟨ι, hι, T, B, h₁, h₂, h₃, h₄, h₅⟩

theorem IsTreeDecomp.mono {G : SimpleGraph V} {T : SimpleGraph ι} {B : ι → Finset V} {k k' : ℕ}
    (h : IsTreeDecomp G T B k) (hk : k ≤ k') : IsTreeDecomp G T B k' :=
  ⟨h.isTree, h.mem_bag, h.adj_mem_bag, h.connected, fun t => (h.card_le t).trans (by omega)⟩

theorem TreewidthLE.mono [Finite V] {G : SimpleGraph V} {k k' : ℕ} (h : TreewidthLE G k)
    (hk : k ≤ k') : TreewidthLE G k' := by
  rw [treewidthLE_iff] at h ⊢
  obtain ⟨ι, hι, T, B, hd⟩ := h
  exact ⟨ι, hι, T, B, hd.mono hk⟩

/-- Transport a tree decomposition along a graph isomorphism by mapping every bag. -/
theorem IsTreeDecomp.map_iso {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    {T : SimpleGraph ι} {B : ι → Finset V} {k : ℕ} (h : IsTreeDecomp G T B k) :
    IsTreeDecomp G' T (fun t => (B t).map e.toEquiv.toEmbedding) k where
  isTree := h.isTree
  mem_bag v' := by
    obtain ⟨t, ht⟩ := h.mem_bag (e.symm v')
    exact ⟨t, Finset.mem_map.2 ⟨e.symm v', ht, by simp⟩⟩
  adj_mem_bag u' v' huv := by
    obtain ⟨t, hu, hv⟩ := h.adj_mem_bag (e.symm u') (e.symm v') (e.symm.map_adj_iff.2 huv)
    exact ⟨t, Finset.mem_map.2 ⟨_, hu, by simp⟩, Finset.mem_map.2 ⟨_, hv, by simp⟩⟩
  connected v' := by
    have hset : {t | v' ∈ (B t).map e.toEquiv.toEmbedding} = {t | e.symm v' ∈ B t} := by
      ext t
      simp only [Set.mem_ofPred_eq, Finset.mem_map_equiv]
      rfl
    rw [hset]
    exact h.connected (e.symm v')
  card_le t := by simpa using h.card_le t

theorem TreewidthLE.of_iso [Finite V] [Finite V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') {k : ℕ} (h : TreewidthLE G k) : TreewidthLE G' k := by
  rw [treewidthLE_iff] at h ⊢
  obtain ⟨ι, hι, T, B, hd⟩ := h
  exact ⟨ι, hι, T, _, hd.map_iso e⟩

theorem treewidthLE_congr [Finite V] [Finite V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (k : ℕ) : TreewidthLE G k ↔ TreewidthLE G' k :=
  ⟨TreewidthLE.of_iso e, TreewidthLE.of_iso e.symm⟩

/-- A graph with at most `k + 1` vertices has the one-bag tree decomposition of width at most
`k`. -/
theorem treewidthLE_of_card_le [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k + 1) : TreewidthLE G k := by
  rw [treewidthLE_iff]
  refine ⟨Unit, inferInstance, ⊥, fun _ => Finset.univ, ⟨IsTree.of_subsingleton,
    fun v => ⟨(), Finset.mem_univ v⟩, fun u v _ => ⟨(), Finset.mem_univ u, Finset.mem_univ v⟩,
    fun v => ?_, fun _ => by simpa using hk⟩⟩
  have : Nonempty ({t : Unit | v ∈ (Finset.univ : Finset V)} : Set Unit) :=
    ⟨⟨(), Finset.mem_univ v⟩⟩
  exact IsTree.of_subsingleton.connected

/-- Restricting every bag to `s` gives a tree decomposition of the induced subgraph on `s`. -/
theorem IsTreeDecomp.induce {G : SimpleGraph V} {T : SimpleGraph ι} {B : ι → Finset V} {k : ℕ}
    (h : IsTreeDecomp G T B k) (s : Set V) [DecidablePred (· ∈ s)] :
    IsTreeDecomp (G.induce s) T (fun t => (B t).subtype (· ∈ s)) k where
  isTree := h.isTree
  mem_bag v := by
    obtain ⟨t, ht⟩ := h.mem_bag v
    exact ⟨t, Finset.mem_subtype.2 ht⟩
  adj_mem_bag u v huv := by
    obtain ⟨t, hu, hv⟩ := h.adj_mem_bag u v huv
    exact ⟨t, Finset.mem_subtype.2 hu, Finset.mem_subtype.2 hv⟩
  connected v := by
    have hset : {t | v ∈ (B t).subtype (· ∈ s)} = {t | (v : V) ∈ B t} := by
      ext t
      simp
    rw [hset]
    exact h.connected v
  card_le t := by
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans (h.card_le t)

/-- Treewidth does not increase under taking induced subgraphs. -/
theorem TreewidthLE.induce [Finite V] {G : SimpleGraph V} {k : ℕ} (h : TreewidthLE G k)
    (s : Set V) : TreewidthLE (G.induce s) k := by
  classical
  rw [treewidthLE_iff] at h ⊢
  obtain ⟨ι, hι, T, B, hd⟩ := h
  exact ⟨ι, hι, T, _, hd.induce s⟩

end HomIndist
