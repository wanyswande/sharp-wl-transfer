/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Treewidth.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Graphs of treewidth at most 1 are forests

One direction of the note "tw(G) ≤ 1 exactly when G is a forest" in
Definition 2.4 of arXiv:2611.05366v1. Restrict a width-1 decomposition to
the vertices of a cycle. Every vertex there has two neighbours on the cycle, which contradicts
1-degeneracy.
-/

public section

namespace HomIndist

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- A finite graph of treewidth at most 1 is acyclic. -/
theorem isAcyclic_of_treewidthLE_one (h : TreewidthLE G 1) : G.IsAcyclic := by
  classical
  have := Fintype.ofFinite V
  intro u c hc
  let s : Set V := {x | x ∈ c.support}
  have hs : TreewidthLE (G.induce s) 1 := h.induce s
  have : Nonempty s := ⟨⟨u, c.start_mem_support⟩⟩
  obtain ⟨⟨x, hx⟩, hdeg⟩ := exists_degree_le_of_treewidthLE hs
  -- the two cycle neighbours of `x` are neighbours of `x` in the induced subgraph
  have hsub : c.toSubgraph.neighborSet x ⊆
      Subtype.val '' (G.induce s).neighborSet ⟨x, hx⟩ := by
    intro y hy
    have hadj : c.toSubgraph.Adj x y := hy
    refine ⟨⟨y, ?_⟩, ?_, rfl⟩
    · exact (Walk.mem_verts_toSubgraph c).1 hadj.snd_mem
    · exact (induce_adj).2 (hadj.adj_sub)
  have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hx
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h2, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_eq_toFinset_card'] at hle
  have hcard : ((G.induce s).neighborSet ⟨x, hx⟩).toFinset.card =
      (G.induce s).degree ⟨x, hx⟩ := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_def]
  omega

/-- A nonempty finite forest is contained in a spanning tree: take a maximal acyclic supergraph. -/
theorem exists_isTree_le_of_isAcyclic [Nonempty V] (hG : G.IsAcyclic) :
    ∃ T : SimpleGraph V, G ≤ T ∧ T.IsTree := by
  obtain ⟨T, hGT, hT⟩ := Finite.exists_le_maximal (p := SimpleGraph.IsAcyclic) hG
  exact ⟨T, hGT, isTree_iff_maximal_isAcyclic.2 ⟨inferInstance, hT⟩⟩

end HomIndist
