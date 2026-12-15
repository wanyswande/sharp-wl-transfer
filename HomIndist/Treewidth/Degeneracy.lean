/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Basic.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Graphs of treewidth at most `k` are `k`-degenerate

A nonempty finite graph with a tree decomposition whose bags have at most `k + 1` vertices has a
vertex of degree at most `k`. The proof takes a leaf `t` of the decomposition tree with neighbour
`s`. If some vertex lies in `B t` but not in `B s`, it lies in no other bag, so all its neighbours
lie in `B t`. Otherwise `B t ⊆ B s`, and deleting `t` gives a smaller decomposition.

As a consequence the complete graph on `n` vertices has treewidth exactly `n - 1`, which is used
without proof in §4.3 of arXiv:2611.05366v1 (Lemmas 4.12 and 4.15).
-/

public section

namespace HomIndist

open SimpleGraph

variable {V : Type*}

/-- A walk in an induced subgraph, mapped back to the ambient graph, stays inside the set. -/
theorem support_map_induce_subset {ι : Type*} {T : SimpleGraph ι} {S : Set ι} {u v : S}
    (p : (T.induce S).Walk u v) : ∀ y ∈ (p.map (Embedding.induce (G := T) S).toHom).support,
      y ∈ S := by
  intro y hy
  rw [Walk.support_map, List.mem_map] at hy
  obtain ⟨z, -, rfl⟩ := hy
  exact z.2

/-- Deleting a vertex `t` with at most one neighbour keeps an induced subgraph connected, as long
as it keeps some vertex. -/
theorem connected_induce_compl_of_subsingleton {ι : Type*} {T : SimpleGraph ι} {S : Set ι}
    {t : ι} (hS : (T.induce S).Connected) (ht : (T.neighborSet t).Subsingleton) {x : ι}
    (hxS : x ∈ S) (hxt : x ≠ t) :
    ((T.induce {t}ᶜ).induce {i : ({t}ᶜ : Set ι) | (i : ι) ∈ S}).Connected := by
  classical
  refine (connected_iff _).2 ⟨fun a b => ?_, ⟨⟨⟨x, hxt⟩, hxS⟩⟩⟩
  obtain ⟨w⟩ := hS.preconnected ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
  obtain ⟨q, hq, hqS⟩ : ∃ q : T.Walk a.1.1 b.1.1, q.IsPath ∧ ∀ y ∈ q.support, y ∈ S :=
    ⟨w.toPath.1.map (Embedding.induce (G := T) S).toHom,
      Walk.IsPath.map (Embedding.induce (G := T) S).injective w.toPath.2,
      support_map_induce_subset w.toPath.1⟩
  have hqt : ∀ y ∈ q.support, y ∈ ({t}ᶜ : Set ι) := by
    intro y hy hyt
    rw [Set.mem_singleton_iff] at hyt
    subst hyt
    exact hq.isTrail.not_mem_support_of_subsingleton_neighborSet (Ne.symm a.1.2)
      (Ne.symm b.1.2) ht hy
  let r := q.induce {t}ᶜ hqt
  have hr : ∀ y ∈ r.support, y ∈ {i : ({t}ᶜ : Set ι) | (i : ι) ∈ S} := by
    intro y hy
    simp only [r, Walk.support_induce, List.mem_attachWith] at hy
    exact hqS _ hy
  exact ⟨r.induce _ hr⟩

variable [DecidableEq V] {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ}

/-- A vertex that lies in only one bag has all its neighbours in that bag. -/
theorem IsTreeDecomp.degree_le_of_forall_eq {ι : Type*} {T : SimpleGraph ι} {B : ι → Finset V}
    (h : IsTreeDecomp G T B k) {v : V} {t : ι} (hvt : v ∈ B t)
    (honly : ∀ i, v ∈ B i → i = t) : G.degree v ≤ k := by
  have hsub : G.neighborFinset v ⊆ (B t).erase v := by
    intro u hu
    rw [mem_neighborFinset] at hu
    obtain ⟨i, hvi, hui⟩ := h.adj_mem_bag v u hu
    obtain rfl := honly i hvi
    exact Finset.mem_erase.2 ⟨(G.ne_of_adj hu).symm, hui⟩
  have h₁ := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hvt] at h₁
  rw [← card_neighborFinset_eq_degree]
  have h₂ := h.card_le t
  omega

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
/-- At a leaf `t` with neighbour `s`, a vertex of `B t` outside `B s` lies in no other bag. -/
theorem IsTreeDecomp.eq_of_mem_of_not_mem_nbr {ι : Type*} {T : SimpleGraph ι}
    {B : ι → Finset V} (h : IsTreeDecomp G T B k) {t s : ι} (hleaf : ∀ x, T.Adj t x → x = s)
    {v : V} (hvt : v ∈ B t) (hvs : v ∉ B s) : ∀ i, v ∈ B i → i = t := by
  intro i hvi
  by_contra hne
  obtain ⟨w⟩ := (h.connected v).preconnected ⟨t, hvt⟩ ⟨i, hvi⟩
  have hnil : ¬ w.Nil := Walk.not_nil_of_ne (fun heq => hne (congrArg Subtype.val heq).symm)
  have hadj := w.adj_snd hnil
  have hs : (w.snd : ι) = s := hleaf _ (by simpa using hadj)
  exact hvs (hs ▸ w.snd.2)

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
/-- Deleting a leaf whose bag lies inside its neighbour's bag gives a tree decomposition. -/
theorem IsTreeDecomp.erase_leaf {ι : Type*} [Finite ι] {T : SimpleGraph ι} {B : ι → Finset V}
    (h : IsTreeDecomp G T B k) {t s : ι} (hts : T.Adj t s) (hleaf : ∀ x, T.Adj t x → x = s)
    (hsub : B t ⊆ B s) :
    IsTreeDecomp G (T.induce {t}ᶜ) (fun i : ({t}ᶜ : Set ι) => B i) k := by
  classical
  have hst : s ≠ t := (T.ne_of_adj hts).symm
  have hsing : (T.neighborSet t).Subsingleton := fun x hx y hy =>
    (hleaf x hx).trans (hleaf y hy).symm
  -- move a bag index off `t`
  have off : ∀ {i : ι} {v : V}, v ∈ B i → ∃ j : ({t}ᶜ : Set ι), v ∈ B j := by
    intro i v hv
    by_cases hit : i = t
    · subst hit; exact ⟨⟨s, hst⟩, hsub hv⟩
    · exact ⟨⟨i, hit⟩, hv⟩
  refine ⟨⟨?_, h.isTree.isAcyclic.induce _⟩, ?_, ?_, ?_, fun i => h.card_le i⟩
  · have := Fintype.ofFinite ι
    have hdeg : T.degree t = 1 :=
      degree_eq_one_iff_existsUnique_adj.2 ⟨s, hts, fun x hx => hleaf x hx⟩
    exact h.isTree.connected.induce_compl_singleton_of_degree_eq_one hdeg
  · intro v
    obtain ⟨i, hi⟩ := h.mem_bag v
    exact off hi
  · intro u v huv
    obtain ⟨i, hu, hv⟩ := h.adj_mem_bag u v huv
    by_cases hit : i = t
    · subst hit; exact ⟨⟨s, hst⟩, hsub hu, hsub hv⟩
    · exact ⟨⟨i, hit⟩, hu, hv⟩
  · intro v
    obtain ⟨i, hi⟩ := h.mem_bag v
    obtain ⟨j, hj⟩ := off hi
    exact connected_induce_compl_of_subsingleton (h.connected v) hsing hj j.2

/-- A nonempty graph with a tree decomposition of width at most `k` has a vertex of degree at most
`k`. -/
theorem IsTreeDecomp.exists_degree_le [Nonempty V] :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] (T : SimpleGraph ι) (B : ι → Finset V),
      Fintype.card ι = n → IsTreeDecomp G T B k → ∃ v, G.degree v ≤ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ T B hcard h
  classical
  have : Nonempty ι := h.isTree.connected.nonempty
  rcases subsingleton_or_nontrivial ι with hι | hι
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨t, ht⟩ := h.mem_bag v
    exact ⟨v, h.degree_le_of_forall_eq ht fun i _ => Subsingleton.elim i t⟩
  · obtain ⟨t, hdeg⟩ := h.isTree.exists_vert_degree_one_of_nontrivial
    obtain ⟨s, hts, hleaf⟩ := degree_eq_one_iff_existsUnique_adj.1 hdeg
    by_cases hsub : B t ⊆ B s
    · have hlt : Fintype.card ({t}ᶜ : Set ι) < n :=
        hcard ▸ Fintype.card_subtype_lt (p := fun i => i ∈ ({t}ᶜ : Set ι)) (x := t) (by simp)
      exact ih _ hlt _ _ rfl (h.erase_leaf hts hleaf hsub)
    · obtain ⟨v, hvt, hvs⟩ := Finset.not_subset.1 hsub
      exact ⟨v, h.degree_le_of_forall_eq hvt (h.eq_of_mem_of_not_mem_nbr hleaf hvt hvs)⟩

/-- Graphs of treewidth at most `k` are `k`-degenerate: a nonempty one has a vertex of degree at
most `k`. -/
theorem exists_degree_le_of_treewidthLE [Nonempty V] (hG : TreewidthLE G k) :
    ∃ v, G.degree v ≤ k := by
  rw [treewidthLE_iff] at hG
  obtain ⟨ι, hι, T, B, h⟩ := hG
  have := Fintype.ofFinite ι
  exact h.exists_degree_le _ T B rfl

/-- The complete graph on `n` vertices does not have treewidth at most `k` when `k + 2 ≤ n`. -/
theorem not_treewidthLE_top {n k : ℕ} (hk : k + 2 ≤ n) :
    ¬ TreewidthLE (⊤ : SimpleGraph (Fin n)) k := by
  intro h
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := exists_degree_le_of_treewidthLE h
  have hdeg : (⊤ : SimpleGraph (Fin n)).degree v = Fintype.card (Fin n) - 1 :=
    complete_graph_degree v
  rw [Fintype.card_fin] at hdeg
  omega

/-- The complete graph on `n` vertices has treewidth exactly `n - 1`: `tw(K_n) ≤ k` iff
`n ≤ k + 1` (used in arXiv:2611.05366v1, Lemmas 4.12 and 4.15). -/
theorem treewidthLE_top_iff {n k : ℕ} :
    TreewidthLE (⊤ : SimpleGraph (Fin n)) k ↔ n ≤ k + 1 := by
  refine ⟨fun h => ?_, fun h => treewidthLE_of_card_le _ (by simpa using h)⟩
  by_contra hn
  exact not_treewidthLE_top (by omega) h

end HomIndist
