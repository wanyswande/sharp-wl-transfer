/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.CFI.Lifts
public import HomIndist.Treewidth.Haven
public import HomIndist.Treewidth.Degeneracy

/-!
# Twisted lifts from a haven

Let `G` have a haven of order `k + 2` and let `F` have a tree decomposition of width at most `k`.
Then every homomorphism `φ : F → G` lifts to the twisted CFI graph `CFI(G, {u₀})`, for any `u₀` in
the haven's region `β(∅)`.

Proof. Put the twist of bag `t` at a robber vertex `r_t ∈ β(φ(B_t))`, outside the bag's image, and
encode it as an edge set `D_t` with odd vertices `{r_t, u₀}`. The bag's vertices then lift to
`(φ a, D_t ∩ E(φ a))`. Along a tree edge `ts`, choose `D_t = D_s ∆ P` for a path `P` from `r_s` to
`r_t` inside `β(φ(B_t) ∩ φ(B_s))`; it avoids the images of the shared vertices, so the two bags
agree there. This is the Duplicator strategy of Neuen (arXiv:2304.07011v2, Lemma 4.3) made static,
and needs no pebble games.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ}

/-- Two points of a haven region are joined by an edge set with odd vertices `{x, y}` that avoids
the cops. -/
theorem Haven.exists_path (h : Haven G k) {Z : Finset V} (hZ : Z.card ≤ k + 1) {x y : V}
    (hx : x ∈ h.region Z) (hy : y ∈ h.region Z) :
    ∃ P : Finset (Sym2 V), P ⊆ G.edgeFinset ∧ oddSet P = {x} ∆ {y} ∧
      ∀ e ∈ P, ∀ v ∈ Z, v ∉ e := by
  obtain ⟨w⟩ := (h.connected Z hZ).preconnected ⟨x, hx⟩ ⟨y, hy⟩
  let q : G.Walk x y := w.toPath.1.map (Embedding.induce (G := G) (h.region Z)).toHom
  have hq : q.IsPath := Walk.IsPath.map (Embedding.induce (G := G) _).injective w.toPath.2
  have hsupp : ∀ v ∈ q.support, v ∈ h.region Z := support_map_induce_subset w.toPath.1
  refine ⟨q.edges.toFinset, fun e he => ?_, oddSet_edges_of_isTrail hq.isTrail, ?_⟩
  · rw [List.mem_toFinset] at he
    exact mem_edgeFinset.2 (q.edges_subset_edgeSet he)
  · intro e he v hv hve
    rw [List.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
    have hvs : v ∈ q.support := by
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact q.fst_mem_support_of_mem_edges he
      · exact q.snd_mem_support_of_mem_edges he
    exact h.disjoint Z hZ v (hsupp v hvs) hv

/-- A function that agrees across every edge of a connected induced subgraph is constant on it. -/
theorem eq_of_preconnected_induce {ι β : Type*} {T : SimpleGraph ι} {S : Set ι}
    (hS : (T.induce S).Preconnected) {f : ι → β}
    (hf : ∀ t s, t ∈ S → s ∈ S → T.Adj t s → f t = f s) {t s : ι} (ht : t ∈ S) (hs : s ∈ S) :
    f t = f s := by
  obtain ⟨w⟩ := hS ⟨t, ht⟩ ⟨s, hs⟩
  have key : ∀ (a b : S) (_ : (T.induce S).Walk a b), f a = f b := by
    intro a b w
    induction w with
    | nil => rfl
    | @cons u v _ hadj _ ih => exact (hf u.1 v.1 u.2 v.2 hadj).trans ih
  exact key _ _ w

/-- The twist family along a tree: twist edge sets `D t` with odd vertices `{r t, u₀}`, where
`r t` is a robber vertex for the cops `X t`, agreeing at shared cops across every tree edge. -/
theorem Haven.exists_twistFamily (h : Haven G k) {u₀ : V} (hu₀ : u₀ ∈ h.region ∅) :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] (T : SimpleGraph ι) (X : ι → Finset V),
      Fintype.card ι = n → T.IsTree → (∀ t, (X t).card ≤ k + 1) →
      ∃ (D : ι → Finset (Sym2 V)) (r : ι → V), (∀ t, r t ∈ h.region (X t)) ∧
        (∀ t, D t ⊆ G.edgeFinset) ∧ (∀ t, oddSet (D t) = {r t} ∆ {u₀}) ∧
        ∀ t s, T.Adj t s → ∀ v ∈ X t ∩ X s, (D t).filter (v ∈ ·) = (D s).filter (v ∈ ·) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ T X hcard hT hX
  classical
  have : Nonempty ι := hT.connected.nonempty
  rcases subsingleton_or_nontrivial ι with hι | hι
  · -- a single bag: send the twist straight to `u₀`
    choose r hr using fun t => h.nonempty (hX t)
    have hr₀ : ∀ t, r t ∈ h.region ∅ := fun t =>
      h.mono ∅ (X t) (Finset.empty_subset _) (hX t) (hr t)
    choose P hPsub hPodd _ using fun t =>
      h.exists_path (Z := ∅) (by simp) (hr₀ t) hu₀
    exact ⟨P, r, hr, hPsub, hPodd, fun t s hts => (T.ne_of_adj hts (Subsingleton.elim t s)).elim⟩
  · -- remove a leaf `t` with neighbour `s`, then extend
    obtain ⟨t, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨s, hts, hleaf⟩ := degree_eq_one_iff_existsUnique_adj.1 hdeg
    have hst : s ≠ t := (T.ne_of_adj hts).symm
    have hT' : (T.induce {t}ᶜ).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
    have hlt : Fintype.card ({t}ᶜ : Set ι) < n :=
      hcard ▸ Fintype.card_subtype_lt (p := fun i => i ∈ ({t}ᶜ : Set ι)) (x := t) (by simp)
    obtain ⟨D', r', hr', hD'sub, hD'odd, hD'cons⟩ :=
      ih _ hlt (T.induce {t}ᶜ) (fun i => X i.1) rfl hT' (fun i => hX i.1)
    let s' : ({t}ᶜ : Set ι) := ⟨s, hst⟩
    obtain ⟨rt, hrt⟩ := h.nonempty (hX t)
    have hZ : (X t ∩ X s).card ≤ k + 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (hX t)
    have hrs : r' s' ∈ h.region (X t ∩ X s) :=
      h.mono _ (X s) Finset.inter_subset_right (hX s) (hr' s')
    have hrt' : rt ∈ h.region (X t ∩ X s) :=
      h.mono _ (X t) Finset.inter_subset_left (hX t) hrt
    obtain ⟨P, hPsub, hPodd, hPavoid⟩ := h.exists_path hZ hrs hrt'
    have hPfilter : ∀ v ∈ X t ∩ X s, P.filter (v ∈ ·) = ∅ := fun v hv =>
      Finset.filter_eq_empty_iff.2 fun e he hve => hPavoid e he v hv hve
    let D : ι → Finset (Sym2 V) := fun i => if hi : i = t then D' s' ∆ P else D' ⟨i, hi⟩
    let r : ι → V := fun i => if hi : i = t then rt else r' ⟨i, hi⟩
    have hDt : D t = D' s' ∆ P := by simp [D]
    have hDs : D s = D' s' := by simp [D, hst, s']
    -- across the edge `ts` the two bags agree at shared cops
    have hedge : ∀ v ∈ X t ∩ X s, (D t).filter (v ∈ ·) = (D s).filter (v ∈ ·) := by
      intro v hv
      rw [hDt, hDs]
      have : (D' s' ∆ P).filter (v ∈ ·) = (D' s').filter (v ∈ ·) ∆ P.filter (v ∈ ·) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_symmDiff]
        tauto
      rw [this, hPfilter v hv]
      ext e
      simp [Finset.mem_symmDiff]
    refine ⟨D, r, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij v hv => ?_⟩
    · by_cases hi : i = t
      · subst hi; simpa [r] using hrt
      · simpa [r, hi] using hr' ⟨i, hi⟩
    · by_cases hi : i = t
      · subst hi
        rw [hDt]
        intro e he
        rcases Finset.mem_symmDiff.1 he with ⟨he, -⟩ | ⟨he, -⟩
        · exact hD'sub s' he
        · exact hPsub he
      · simpa [D, hi] using hD'sub ⟨i, hi⟩
    · by_cases hi : i = t
      · subst hi
        rw [hDt, oddSet_symmDiff, hD'odd s', hPodd]
        simp only [r, dite_true]
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        tauto
      · simpa [D, r, hi] using hD'odd ⟨i, hi⟩
    · by_cases hi : i = t
      · subst hi
        obtain rfl := hleaf j hij
        exact hedge v hv
      · by_cases hj : j = t
        · subst hj
          obtain rfl := hleaf i hij.symm
          rw [Finset.inter_comm] at hv
          exact (hedge v hv).symm
        · simpa [D, hi, hj] using hD'cons ⟨i, hi⟩ ⟨j, hj⟩ hij v hv

/-- **Twisted lifts from a haven.** If `G` has a haven of order `k + 2` and `F` has a tree
decomposition of width at most `k`, then every homomorphism `F → G` lifts to `CFI(G, {u₀})` for
any `u₀ ∈ β(∅)`. -/
theorem Haven.nonempty_lifts (h : Haven G k) {W : Type*} {F : SimpleGraph W} {ι : Type*}
    [Finite ι] {T : SimpleGraph ι} {B : ι → Finset W} (hd : IsTreeDecomp F T B k) (φ : F →g G)
    {u₀ : V} (hu₀ : u₀ ∈ h.region ∅) : Nonempty (Lifts G {u₀} F φ) := by
  classical
  have := Fintype.ofFinite ι
  let X : ι → Finset V := fun t => (B t).image φ
  have hX : ∀ t, (X t).card ≤ k + 1 := fun t => Finset.card_image_le.trans (hd.card_le t)
  obtain ⟨D, r, hr, hDsub, hDodd, hDcons⟩ := h.exists_twistFamily hu₀ _ T X rfl hd.isTree hX
  -- all bags containing `a` agree at `φ a`
  have hconst : ∀ a t s, a ∈ B t → a ∈ B s →
      (D t).filter (φ a ∈ ·) = (D s).filter (φ a ∈ ·) := fun a t s ht hs =>
    eq_of_preconnected_induce (hd.connected a).preconnected
      (f := fun t => (D t).filter (φ a ∈ ·))
      (fun t s ht hs hts => hDcons t s hts (φ a)
        (Finset.mem_inter.2 ⟨Finset.mem_image_of_mem φ ht, Finset.mem_image_of_mem φ hs⟩)) ht hs
  let bag : W → ι := fun a => (hd.mem_bag a).choose
  have hbag : ∀ a, a ∈ B (bag a) := fun a => (hd.mem_bag a).choose_spec
  -- the parity is right because `φ a` is not the robber vertex of its bag
  have hpar : ∀ a, ((D (bag a)).filter (φ a ∈ ·)).card % 2 = cfiParity {u₀} (φ a) := by
    intro a
    have hnot : φ a ≠ r (bag a) := fun heq =>
      h.disjoint _ (hX _) _ (hr (bag a)) (heq ▸ Finset.mem_image_of_mem φ (hbag a))
    have hodd := hDodd (bag a)
    have hmem : φ a ∈ oddSet (D (bag a)) ↔ φ a = u₀ := by
      rw [hodd, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_singleton]
      tauto
    rw [mem_oddSet] at hmem
    unfold degIn at hmem
    unfold cfiParity
    split_ifs with hu
    · exact hmem.2 (Finset.mem_singleton.1 hu)
    · have := Nat.mod_two_eq_zero_or_one ((D (bag a)).filter (φ a ∈ ·)).card
      have hu' : φ a ≠ u₀ := fun h => hu (Finset.mem_singleton.2 h)
      tauto
  refine ⟨⟨⟨fun a => ⟨(φ a, (D (bag a)).filter (φ a ∈ ·)), fun e he => ?_, hpar a⟩,
    fun {a b} hab => ?_⟩, ?_⟩⟩
  · rw [Finset.mem_filter] at he ⊢
    exact ⟨hDsub _ he.1, he.2⟩
  · obtain ⟨t, hat, hbt⟩ := hd.adj_mem_bag a b hab
    refine ⟨φ.map_rel hab, ?_⟩
    show s(φ a, φ b) ∈ (D (bag a)).filter (φ a ∈ ·) ↔
      s(φ a, φ b) ∈ (D (bag b)).filter (φ b ∈ ·)
    rw [hconst a (bag a) t (hbag a) hat, hconst b (bag b) t (hbag b) hbt]
    simp [Finset.mem_filter]
  · ext a
    rfl

end HomIndist
