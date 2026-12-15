/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Basic.Treewidth
public import HomIndist.Treewidth.Degeneracy

/-!
# Partial tree decompositions

Following Mazoit (arXiv:1309.2266), a *partial decomposition* of width `k` is a tree decomposition
in which bags may have more than `k + 1` vertices, but only at leaves whose neighbour's bag is
small. The *flap* of such a big leaf `t` with neighbour `u` is `W t \ W u`. A partial decomposition
without flaps is a tree decomposition of width `k`.

We allow a decomposition of the subgraph induced on a set `P` of vertices, with all bags inside
`P`, so that decompositions of two sides of a separation can be glued.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph

variable {V ι : Type*}

/-- `(T, W)` is a partial decomposition of width `k` of the subgraph of `G` induced on `P`. -/
structure IsPartialDecomp (G : SimpleGraph V) (P : Set V) (T : SimpleGraph ι) (W : ι → Finset V)
    (k : ℕ) : Prop where
  isTree : T.IsTree
  subset : ∀ t, ∀ v ∈ W t, v ∈ P
  mem_bag : ∀ v ∈ P, ∃ t, v ∈ W t
  adj_mem_bag : ∀ u v, u ∈ P → v ∈ P → G.Adj u v → ∃ t, u ∈ W t ∧ v ∈ W t
  connected : ∀ v ∈ P, (T.induce {t | v ∈ W t}).Connected
  big : ∀ t, k + 1 < (W t).card →
    ∃ u, T.Adj t u ∧ (∀ s, T.Adj t s → s = u) ∧ (W u).card ≤ k + 1

variable [DecidableEq V]

/-- `Z` is the flap of the big leaf `t`: `Z = W t \ W u` for the neighbour `u` of `t`. -/
def IsFlapAt (T : SimpleGraph ι) (W : ι → Finset V) (k : ℕ) (t : ι) (Z : Finset V) : Prop :=
  k + 1 < (W t).card ∧ ∃ u, T.Adj t u ∧ Z = W t \ W u

variable {G : SimpleGraph V} {P : Set V} {T : SimpleGraph ι} {W : ι → Finset V} {k : ℕ}

omit [DecidableEq V] in
/-- A vertex in the bag of a leaf but not in its neighbour's bag lies in no other bag. -/
theorem IsPartialDecomp.eq_of_mem_flap (hD : IsPartialDecomp G P T W k) {t u : ι}
    (hleaf : ∀ s, T.Adj t s → s = u) {v : V} (hvt : v ∈ W t) (hvu : v ∉ W u) :
    ∀ s, v ∈ W s → s = t := by
  intro s hvs
  by_contra hne
  obtain ⟨w⟩ := (hD.connected v (hD.subset t v hvt)).preconnected ⟨t, hvt⟩ ⟨s, hvs⟩
  have hnil : ¬ w.Nil := Walk.not_nil_of_ne (fun heq => hne (congrArg Subtype.val heq).symm)
  have hadj := w.adj_snd hnil
  have hu : (w.snd : ι) = u := hleaf _ (by simpa using hadj)
  exact hvu (hu ▸ w.snd.2)

/-- The leaf of a flap has a unique neighbour. -/
theorem IsPartialDecomp.leaf_of_isFlapAt (hD : IsPartialDecomp G P T W k) {t : ι} {Z : Finset V}
    (hZ : IsFlapAt T W k t Z) :
    ∃ u, T.Adj t u ∧ (∀ s, T.Adj t s → s = u) ∧ (W u).card ≤ k + 1 ∧ Z = W t \ W u := by
  obtain ⟨hbig, u', hu', rfl⟩ := hZ
  obtain ⟨u, htu, hleaf, hsmall⟩ := hD.big t hbig
  obtain rfl := hleaf u' hu'
  exact ⟨u', hu', hleaf, hsmall, rfl⟩

/-- Every vertex of the flap of `t` lies only in the bag `t`. -/
theorem IsPartialDecomp.eq_of_mem_of_isFlapAt (hD : IsPartialDecomp G P T W k) {t : ι}
    {Z : Finset V} (hZ : IsFlapAt T W k t Z) {v : V} (hv : v ∈ Z) : ∀ s, v ∈ W s → s = t := by
  obtain ⟨u, htu, hleaf, -, rfl⟩ := hD.leaf_of_isFlapAt hZ
  rw [Finset.mem_sdiff] at hv
  exact hD.eq_of_mem_flap hleaf hv.1 hv.2

theorem IsFlapAt.subset {t : ι} {Z : Finset V} (hZ : IsFlapAt T W k t Z) : Z ⊆ W t := by
  obtain ⟨-, u, -, rfl⟩ := hZ
  exact Finset.sdiff_subset

theorem IsPartialDecomp.nonempty_of_isFlapAt (hD : IsPartialDecomp G P T W k) {t : ι}
    {Z : Finset V} (hZ : IsFlapAt T W k t Z) : Z.Nonempty := by
  obtain ⟨u, -, -, hsmall, rfl⟩ := hD.leaf_of_isFlapAt hZ
  rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
  intro h
  have := Finset.card_le_card h
  have := hZ.1
  omega

/-- Flaps of different leaves are different (indeed disjoint). -/
theorem IsPartialDecomp.ne_of_isFlapAt (hD : IsPartialDecomp G P T W k) {t s : ι}
    {Z Z' : Finset V} (hZ : IsFlapAt T W k t Z) (hZ' : IsFlapAt T W k s Z') (hts : t ≠ s) :
    Z ≠ Z' := by
  rintro rfl
  obtain ⟨v, hv⟩ := hD.nonempty_of_isFlapAt hZ
  exact hts ((hD.eq_of_mem_of_isFlapAt hZ' hv t (hZ.subset hv)))

/-- A partial decomposition of the whole graph without flaps is a tree decomposition. -/
theorem IsPartialDecomp.isTreeDecomp (hD : IsPartialDecomp G Set.univ T W k)
    (hflap : ∀ t Z, ¬ IsFlapAt T W k t Z) : IsTreeDecomp G T W k where
  isTree := hD.isTree
  mem_bag v := hD.mem_bag v trivial
  adj_mem_bag u v huv := hD.adj_mem_bag u v trivial trivial huv
  connected v := hD.connected v trivial
  card_le t := by
    by_contra h
    obtain ⟨u, htu, -, -⟩ := hD.big t (by omega)
    exact hflap t _ ⟨by omega, u, htu, rfl⟩

theorem IsPartialDecomp.treewidthLE [Finite V] {ι : Type} [Finite ι] {T : SimpleGraph ι}
    {W : ι → Finset V} (hD : IsPartialDecomp G Set.univ T W k)
    (hflap : ∀ t Z, ¬ IsFlapAt T W k t Z) : TreewidthLE G k := by
  rw [treewidthLE_iff]
  exact ⟨ι, inferInstance, T, W, hD.isTreeDecomp hflap⟩

/-- Restricting every bag to a smaller vertex set `P'` keeps a partial decomposition, and only
shrinks flaps. -/
theorem IsPartialDecomp.restrict (hD : IsPartialDecomp G P T W k) {P' : Set V} (hP : P' ⊆ P) :
    ∃ W' : ι → Finset V, (∀ t v, v ∈ W' t ↔ v ∈ W t ∧ v ∈ P') ∧ IsPartialDecomp G P' T W' k ∧
      ∀ t Z, IsFlapAt T W' k t Z → ∃ Z', IsFlapAt T W k t Z' ∧ Z ⊆ Z' := by
  classical
  let W' : ι → Finset V := fun t => (W t).filter (· ∈ P')
  have hW' : ∀ t v, v ∈ W' t ↔ v ∈ W t ∧ v ∈ P' := fun t v => Finset.mem_filter
  have hcard : ∀ t, (W' t).card ≤ (W t).card := fun t => Finset.card_filter_le _ _
  refine ⟨W', hW', ⟨hD.isTree, fun t v hv => ((hW' t v).1 hv).2, fun v hv => ?_,
    fun u v hu hv huv => ?_, fun v hv => ?_, fun t ht => ?_⟩, fun t Z hZ => ?_⟩
  · obtain ⟨t, ht⟩ := hD.mem_bag v (hP hv)
    exact ⟨t, (hW' t v).2 ⟨ht, hv⟩⟩
  · obtain ⟨t, hut, hvt⟩ := hD.adj_mem_bag u v (hP hu) (hP hv) huv
    exact ⟨t, (hW' t u).2 ⟨hut, hu⟩, (hW' t v).2 ⟨hvt, hv⟩⟩
  · have : {t | v ∈ W' t} = {t | v ∈ W t} := by
      ext t
      simp [hW', hv]
    rw [this]
    exact hD.connected v (hP hv)
  · obtain ⟨u, htu, hleaf, hsmall⟩ := hD.big t ((ht.trans_le (hcard t)))
    exact ⟨u, htu, hleaf, (hcard u).trans hsmall⟩
  · obtain ⟨hbig, u, htu, rfl⟩ := hZ
    refine ⟨W t \ W u, ⟨hbig.trans_le (hcard t), u, htu, rfl⟩, fun v hv => ?_⟩
    rw [Finset.mem_sdiff, hW', hW'] at hv
    rw [Finset.mem_sdiff]
    exact ⟨hv.1.1, fun h => hv.2 ⟨h, hv.1.2⟩⟩

end HomIndist
