/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Treewidth.Partial
public import HomIndist.Treewidth.Separation

/-!
# Shifting a partial decomposition across a minimum separator

This is the claim in the proof of Mazoit's lemma (arXiv:1309.2266, Lemma 1). Let `X` be the flap
of a leaf `x` of a partial decomposition `(T, W)` of `G`, and let `S` be a smallest set that avoids
`X` and `Y` and separates them. Let `R` be the set of vertices reachable from `X` avoiding `S`.
Restricting every bag to the complement `B` of `R` and adding each `s ∈ S` along the tree path
from `x` to a bag containing `s` gives a partial decomposition of `G[B]`, with bag `S` at `x`,
whose flaps lie in flaps of `(T, W)` at leaves other than `x`.

Mazoit bounds the new bags with Menger's theorem. We use an exchange argument instead: if a bag
`W t` gained more vertices of `S` than it lost vertices of `R`, trading them would give a smaller
separator.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph

variable {V ι : Type*}

/-- Deleting a vertex with at most one neighbour keeps an induced subgraph connected, as long as
it keeps some vertex. -/
theorem connected_induce_diff_singleton {T : SimpleGraph ι} {A : Set ι} {x y : ι}
    (hA : (T.induce A).Connected) (hx : (T.neighborSet x).Subsingleton) (hy : y ∈ A)
    (hyx : y ≠ x) : (T.induce (A \ {x})).Connected := by
  classical
  have : Nonempty ↥(A \ {x}) := ⟨⟨y, hy, hyx⟩⟩
  refine Connected.mk fun a b => ?_
  obtain ⟨w⟩ := hA.preconnected ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩
  let q : T.Walk a.1 b.1 := w.toPath.1.map (Embedding.induce (G := T) A).toHom
  have hq : q.IsPath := Walk.IsPath.map (Embedding.induce (G := T) A).injective w.toPath.2
  have hqA : ∀ z ∈ q.support, z ∈ A := support_map_induce_subset w.toPath.1
  have hqx : ∀ z ∈ q.support, z ∈ A \ {x} := by
    intro z hz
    refine ⟨hqA z hz, fun hzx => ?_⟩
    rw [Set.mem_singleton_iff] at hzx
    subst hzx
    exact hq.isTrail.not_mem_support_of_subsingleton_neighborSet (fun h => a.2.2 h.symm)
      (fun h => b.2.2 h.symm) hx hz
  exact ⟨q.induce _ hqx⟩

variable [DecidableEq V] {G : SimpleGraph V} {P : Set V} {T : SimpleGraph ι} {W : ι → Finset V}
  {k : ℕ}

omit [DecidableEq V] in
/-- Two bags containing `v` are joined by a tree walk avoiding any node whose bag misses `v`. -/
theorem IsPartialDecomp.exists_walk_avoid (hD : IsPartialDecomp G P T W k) {v : V} (hv : v ∈ P)
    {t a b : ι} (hvt : v ∉ W t) (ha : v ∈ W a) (hb : v ∈ W b) :
    ∃ w : T.Walk a b, t ∉ w.support := by
  obtain ⟨w⟩ := (hD.connected v hv).preconnected ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨w.map (Embedding.induce (G := T) _).toHom, fun h => hvt (support_map_induce_subset w t h)⟩

variable (G) in
/-- `S` avoids `X` and `Y` and separates them. -/
def IsSeparator (X Y S : Finset V) : Prop :=
  (∀ v ∈ S, v ∉ X) ∧ (∀ v ∈ S, v ∉ Y) ∧ Separates G ↑X ↑Y ↑S

omit [DecidableEq V] in
theorem IsSeparator.symm {X Y S : Finset V} (h : IsSeparator G X Y S) : IsSeparator G Y X S :=
  ⟨h.2.1, h.1, separates_comm.1 h.2.2⟩

/-- **Mazoit's shifting claim.** -/
theorem IsPartialDecomp.shift [Finite ι] (hD : IsPartialDecomp G Set.univ T W k) {x : ι}
    {X Y S : Finset V} (hX : IsFlapAt T W k x X) (hS : IsSeparator G X Y S)
    (hmin : ∀ S', IsSeparator G X Y S' → S.card ≤ S'.card) (hSk : S.card ≤ k + 1) :
    ∃ W₁ : ι → Finset V, IsPartialDecomp G {v | ¬ ReachAvoid G ↑X ↑S v} T W₁ k ∧ W₁ x = S ∧
      ∀ t Z, IsFlapAt T W₁ k t Z → t ≠ x ∧ ∃ Z', IsFlapAt T W k t Z' ∧ Z ⊆ Z' := by
  classical
  obtain ⟨x', hxx', hleafx, hsmallx, hXeq⟩ := hD.leaf_of_isFlapAt hX
  have hx'x : x' ≠ x := (T.ne_of_adj hxx').symm
  let R : V → Prop := fun v => ReachAvoid G ↑X ↑S v
  have hXonly : ∀ a ∈ X, ∀ s, a ∈ W s → s = x := fun a ha => hD.eq_of_mem_of_isFlapAt hX ha
  have hXR : ∀ a ∈ X, R a := fun a ha =>
    ReachAvoid.base (by simpa using ha) (fun h => hS.1 a (by simpa using h) ha)
  have hRS : ∀ v, R v → v ∉ S := fun v hv h => hv.not_mem (by simpa using h)
  -- a vertex of `W x` outside `R` lies in `W x'`
  have hWx : ∀ v, v ∈ W x → ¬ R v → v ∈ W x' := by
    intro v hv hR
    by_contra h
    exact hR (hXR v (hXeq ▸ Finset.mem_sdiff.2 ⟨hv, h⟩))
  -- tree paths from `x` to a bag of each vertex
  have hτ : ∀ s, ∃ t, s ∈ W t := fun s => hD.mem_bag s trivial
  choose τ hτ using hτ
  let p : ∀ s, T.Walk x (τ s) := fun s =>
    (hD.isTree.connected.preconnected x (τ s)).some.bypass
  have hp : ∀ s, (p s).IsPath := fun s => Walk.bypass_isPath _
  -- every tree walk from `x` to `τ s` passes through all nodes of `p s`
  have hpath : ∀ s t, t ∈ (p s).support → ∀ w : T.Walk x (τ s), t ∈ w.support := by
    intro s t ht w
    have := (hD.isTree.isAcyclic.subsingleton_path x (τ s)).elim
      ⟨w.bypass, w.bypass_isPath⟩ ⟨p s, hp s⟩
    have hw : w.bypass = p s := congrArg Subtype.val this
    exact w.support_bypass_subset_support (hw ▸ ht)
  let Q : ι → Finset V := fun t => S.filter fun s => t ∈ (p s).support
  -- the exchange argument
  have hexch : ∀ t, t ≠ x →
      ((Q t).filter (· ∉ W t)).card ≤ ((W t).filter R).card := by
    intro t htx
    let A := (Q t).filter (· ∉ W t)
    have hAS : A ⊆ S := fun v hv => (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).1
    let S'' := (S \ A) ∪ (W t).filter R
    -- reachability avoiding `S''` stays on `x`'s side of `t`
    have key : ∀ v, ReachAvoid G ↑X ↑S'' v →
        R v ∧ ∀ t', v ∈ W t' → ∃ w : T.Walk x t', t ∉ w.support := by
      intro v hv
      induction hv with
      | @base a ha _ =>
        have ha' : a ∈ X := by simpa using ha
        refine ⟨hXR a ha', fun t' ht' => ?_⟩
        obtain rfl := hXonly a ha' t' ht'
        exact ⟨Walk.nil, by simpa using htx⟩
      | @step u v _ huv hvS'' ih =>
        obtain ⟨t₀, hu₀, hv₀⟩ := hD.adj_mem_bag u v trivial trivial huv
        obtain ⟨w₀, hw₀⟩ := ih.2 t₀ hu₀
        have hvS''' : v ∉ S'' := by simpa using hvS''
        by_cases hvS : v ∈ S
        · exfalso
          have hvA : v ∈ A := by
            by_contra hvA
            exact hvS''' (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hvS, hvA⟩))
          obtain ⟨hvQ, hvt⟩ := Finset.mem_filter.1 hvA
          obtain ⟨w₁, hw₁⟩ := hD.exists_walk_avoid (Set.mem_univ v) hvt hv₀ (hτ v)
          have := hpath v t (Finset.mem_filter.1 hvQ).2 (w₀.append w₁)
          rw [Walk.mem_support_append_iff] at this
          rcases this with h | h
          · exact hw₀ h
          · exact hw₁ h
        · have hRv : R v := ReachAvoid.step ih.1 huv (by simpa using hvS)
          have hvt : v ∉ W t := fun h =>
            hvS''' (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, hRv⟩))
          refine ⟨hRv, fun t' ht' => ?_⟩
          obtain ⟨w₁, hw₁⟩ := hD.exists_walk_avoid (Set.mem_univ v) hvt hv₀ ht'
          refine ⟨w₀.append w₁, fun h => ?_⟩
          rw [Walk.mem_support_append_iff] at h
          rcases h with h | h
          · exact hw₀ h
          · exact hw₁ h
    have hsep : IsSeparator G X Y S'' := by
      refine ⟨fun v hv hvX => ?_, fun v hv hvY => ?_, fun v hv => hS.2.2 v (key v hv).1⟩
      · rcases Finset.mem_union.1 hv with h | h
        · exact hS.1 v (Finset.mem_sdiff.1 h).1 hvX
        · exact htx (hXonly v hvX t (Finset.mem_filter.1 h).1)
      · rcases Finset.mem_union.1 hv with h | h
        · exact hS.2.1 v (Finset.mem_sdiff.1 h).1 hvY
        · exact hS.2.2 v (Finset.mem_filter.1 h).2 (by simpa using hvY)
    show A.card ≤ ((W t).filter R).card
    have h₁ : S.card ≤ ((S \ A) ∪ (W t).filter R).card := hmin S'' hsep
    have h₂ := Finset.card_union_le (S \ A) ((W t).filter R)
    have h₃ := Finset.card_sdiff_of_subset hAS
    have h₄ := Finset.card_le_card hAS
    omega
  -- the new bags
  let W₁ : ι → Finset V := fun t => if t = x then S else (W t).filter (fun v => ¬ R v) ∪ Q t
  have hW₁x : W₁ x = S := by simp [W₁]
  have hW₁ : ∀ t, t ≠ x → ∀ v, v ∈ W₁ t ↔ (v ∈ W t ∧ ¬ R v) ∨ (v ∈ S ∧ t ∈ (p v).support) := by
    intro t ht v
    simp [W₁, ht, Q]
  have hcard : ∀ t, t ≠ x → (W₁ t).card ≤ (W t).card := by
    intro t ht
    have hsub : W₁ t ⊆ (W t).filter (fun v => ¬ R v) ∪ (Q t).filter (· ∉ W t) := by
      intro v hv
      rw [hW₁ t ht] at hv
      rcases hv with h | ⟨hvS, hvt⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 h)
      · by_cases hvW : v ∈ W t
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hvW, fun h => hRS v h hvS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hvS, hvt⟩, hvW⟩)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le ((W t).filter (fun v => ¬ R v)) ((Q t).filter (· ∉ W t))
    have h₃ := Finset.card_filter_add_card_filter_not (s := W t) R
    have h₄ := hexch t ht
    omega
  have hsmall : ∀ t, (W₁ t).card ≤ k + 1 ∨ (t ≠ x ∧ k + 1 < (W t).card) := by
    intro t
    by_cases ht : t = x
    · left; rw [ht, hW₁x]; exact hSk
    · by_cases h : (W₁ t).card ≤ k + 1
      · exact Or.inl h
      · exact Or.inr ⟨ht, by have := hcard t ht; omega⟩
  refine ⟨W₁, ⟨hD.isTree, fun t v hv => ?_, fun v hv => ?_, fun u v hu hv huv => ?_,
    fun v hv => ?_, fun t ht => ?_⟩, hW₁x, fun t Z hZ => ?_⟩
  · -- bags lie outside `R`
    by_cases ht : t = x
    · rw [ht, hW₁x] at hv
      exact fun h => hRS v h hv
    · rcases (hW₁ t ht v).1 hv with h | h
      · exact h.2
      · exact fun h' => hRS v h' h.1
  · -- every vertex outside `R` is covered
    obtain ⟨t, ht⟩ := hD.mem_bag v trivial
    by_cases htx : t = x
    · subst htx
      exact ⟨x', (hW₁ x' hx'x v).2 (Or.inl ⟨hWx v ht hv, hv⟩)⟩
    · exact ⟨t, (hW₁ t htx v).2 (Or.inl ⟨ht, hv⟩)⟩
  · -- every edge outside `R` is covered
    obtain ⟨t, hut, hvt⟩ := hD.adj_mem_bag u v trivial trivial huv
    by_cases htx : t = x
    · subst htx
      exact ⟨x', (hW₁ x' hx'x u).2 (Or.inl ⟨hWx u hut hu, hu⟩),
        (hW₁ x' hx'x v).2 (Or.inl ⟨hWx v hvt hv, hv⟩)⟩
    · exact ⟨t, (hW₁ t htx u).2 (Or.inl ⟨hut, hu⟩), (hW₁ t htx v).2 (Or.inl ⟨hvt, hv⟩)⟩
  · -- the bags containing `v` are connected
    have hv' : ¬ R v := hv
    by_cases hvS : v ∈ S
    · have hset : {t | v ∈ W₁ t} = {t | v ∈ W t} ∪ {t | t ∈ (p v).support} := by
        ext t
        by_cases htx : t = x
        · subst htx
          simp [hW₁x, hvS, Walk.start_mem_support]
        · simp only [Set.mem_ofPred_eq, Set.mem_union, hW₁ t htx]
          tauto
      rw [hset]
      exact induce_union_connected (hD.connected v trivial).preconnected
        (p v).connected_induce_support.preconnected ⟨τ v, hτ v, (p v).end_mem_support⟩
    · have hset : {t | v ∈ W₁ t} = {t | v ∈ W t} \ {x} := by
        ext t
        by_cases htx : t = x
        · subst htx
          simp [hW₁x, hvS]
        · simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, hW₁ t htx]
          tauto
      rw [hset]
      have hsub : (T.neighborSet x).Subsingleton := fun a ha b hb =>
        (hleafx a ha).trans (hleafx b hb).symm
      obtain ⟨t₀, ht₀⟩ := hD.mem_bag v trivial
      by_cases ht₀x : t₀ = x
      · subst ht₀x
        exact connected_induce_diff_singleton (hD.connected v trivial) hsub
          (show v ∈ W x' from hWx v ht₀ hv') hx'x
      · exact connected_induce_diff_singleton (hD.connected v trivial) hsub
          (show v ∈ W t₀ from ht₀) ht₀x
  · -- big bags are leaves with small neighbours
    rcases hsmall t with h | ⟨htx, hbig⟩
    · omega
    obtain ⟨u, htu, hleaf, hu⟩ := hD.big t hbig
    refine ⟨u, htu, hleaf, ?_⟩
    by_cases hux : u = x
    · rw [hux, hW₁x]; exact hSk
    · exact (hcard u hux).trans hu
  · -- flaps shrink
    obtain ⟨hbig, u, htu, rfl⟩ := hZ
    rcases hsmall t with h | ⟨htx, hbigW⟩
    · omega
    obtain ⟨u', htu', hleaf, hu'⟩ := hD.big t hbigW
    obtain rfl := hleaf u htu
    have hux : u ≠ x := by
      rintro rfl
      have := hleafx t htu.symm
      subst this
      omega
    refine ⟨htx, W t \ W u, ⟨hbigW, u, htu, rfl⟩, fun v hv => ?_⟩
    rw [Finset.mem_sdiff] at hv ⊢
    have hsubt : (T.neighborSet t).Subsingleton := fun a ha b hb =>
      (hleaf a ha).trans (hleaf b hb).symm
    have hvt : v ∈ W t ∧ ¬ R v := by
      rcases (hW₁ t htx v).1 hv.1 with h | ⟨hvS, hts⟩
      · exact h
      · refine ⟨?_, fun h => hRS v h hvS⟩
        by_cases hτt : τ v = t
        · exact hτt ▸ hτ v
        · exact absurd hts ((hp v).isTrail.not_mem_support_of_subsingleton_neighborSet
            htx (Ne.symm hτt) hsubt)
    exact ⟨hvt.1, fun h => hv.2 ((hW₁ u hux v).2 (Or.inl ⟨h, hvt.2⟩))⟩

end HomIndist
