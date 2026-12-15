import WLTransferProof

/-!
# Section 5: Theorem 2 — Multi-Step Path Witness (Zero Sign Condition)

Witness construction for a case of the transfer problem in arXiv:2611.05366.
For every `r ≥ 3`, `k ≥ 2`, and nonempty `S ⊆ {1, ..., r - 1}` with minimum element `s = min S`
such that `d = r - s` divides `r` (so `r = L * d` with `L ≥ 2`, which holds in particular for
EVERY `S = {r - 1}` including the triangle graph `r = 3, S = {2}`):
there exists a finite simple graph `G^path_{r,k,L}` of treewidth at most `k` such that:
1. A canonical valid gadget assignment `g*` realizes `K_{r*(k+1)}`;
2. EVERY valid realizing gadget assignment `g` of `K_{r*(k+1)}` uses ONLY matchings of size `s`
   on every edge (hence every realizing assignment has weight `(+1)^|E| = +1`, zero cancellation!);
3. Therefore `beta_{r,S}(G^path_{r,k,L}, K_{r*(k+1)}) ≥ 1 > 0`.
-/

namespace WLCert

open Finset

/-- Internal vertices of the path witness graph `G^path_{r,k,L}`:
each path `q ∈ BipQ r k` has `L - 1` internal vertices `R_0, ..., R_{L-2}`. -/
abbrev PathV (r k L : ℕ) := Fin (k + 1) ⊕ (BipQ r k × Fin (L - 1))

/-- The `t`-th vertex (`0 ≤ t ≤ L`) along path `q` from `P_a` (`t = 0`) to `P_b` (`t = L`). -/
def pathNode {r k L : ℕ} (q : BipQ r k) (t : Fin (L + 1)) : PathV r k L :=
  if h0 : t.val = 0 then Sum.inl q.1.1.1
  else if hL : t.val = L then Sum.inl q.1.1.2
  else Sum.inr (q, ⟨t.val - 1, by omega⟩)

theorem pathNode_zero {r k L : ℕ} (q : BipQ r k) (t : Fin (L + 1)) (h0 : t.val = 0) :
    pathNode q t = Sum.inl q.1.1.1 := by
  simp [pathNode, h0]

theorem pathNode_last {r k L : ℕ} (hL : 1 ≤ L) (q : BipQ r k) (t : Fin (L + 1)) (ht : t.val = L) :
    pathNode q t = Sum.inl q.1.1.2 := by
  have h0 : t.val ≠ 0 := by omega
  rw [pathNode, dif_neg h0, dif_pos ht]

theorem pathNode_mid {r k L : ℕ} (q : BipQ r k) (t : Fin (L + 1)) (h0 : t.val ≠ 0) (hL : t.val ≠ L) :
    pathNode q t = Sum.inr (q, ⟨t.val - 1, by omega⟩) := by
  simp [pathNode, h0, hL]

/-- The `i`-th directed edge (`i : Fin L`) along path `q`. -/
def pathEdge {r k L : ℕ} (q : BipQ r k) (i : Fin L) : PathV r k L × PathV r k L :=
  (pathNode q i.castSucc, pathNode q i.succ)

/-- Directed edge set of `G^path_{r,k,L}`. -/
def pathEdges (r k L : ℕ) : Finset (PathV r k L × PathV r k L) :=
  (univ : Finset (BipQ r k × Fin L)).image fun p => pathEdge p.1 p.2

/-- Undirected adjacency relation of `G^path_{r,k,L}`. -/
def pathAdj (r k L : ℕ) (x y : PathV r k L) : Prop :=
  (x, y) ∈ pathEdges r k L ∨ (y, x) ∈ pathEdges r k L

theorem pathEdge_mem {r k L : ℕ} (q : BipQ r k) (i : Fin L) :
    pathEdge q i ∈ pathEdges r k L :=
  mem_image_of_mem _ (mem_univ (q, i))

theorem pathEdge_inj {r k L : ℕ} (hL : 2 ≤ L) :
    Function.Injective (fun p : BipQ r k × Fin L => pathEdge p.1 p.2) := by
  rintro ⟨q₁, i₁⟩ ⟨q₂, i₂⟩ heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  by_cases hi1 : i₁.val = 0
  · have hsucc1_0 : i₁.succ.val ≠ 0 := by simp
    have hsucc1_L : i₁.succ.val ≠ L := by simp [hi1]; omega
    rw [pathNode_mid q₁ i₁.succ hsucc1_0 hsucc1_L] at h2
    by_cases hsucc2_L : i₂.succ.val = L
    · rw [pathNode_last (by omega) q₂ i₂.succ hsucc2_L] at h2
      exact (Sum.inr_ne_inl h2).elim
    · have hsucc2_0 : i₂.succ.val ≠ 0 := by simp
      rw [pathNode_mid q₂ i₂.succ hsucc2_0 hsucc2_L] at h2
      obtain ⟨rfl, hi⟩ := Prod.mk.inj (Sum.inr.inj h2)
      have hv : i₁.succ.val - 1 = i₂.succ.val - 1 := @congrArg (Fin (L - 1)) ℕ _ _ Fin.val hi
      have hi_eq : i₁.val = i₂.val := by simp only [Fin.val_succ] at hv; omega
      exact Prod.ext rfl (Fin.ext hi_eq)
  · have hcast1_0 : i₁.castSucc.val ≠ 0 := by simp [hi1]
    have hcast1_L : i₁.castSucc.val ≠ L := by simp; omega
    rw [pathNode_mid q₁ i₁.castSucc hcast1_0 hcast1_L] at h1
    by_cases hcast2_0 : i₂.castSucc.val = 0
    · rw [pathNode_zero q₂ i₂.castSucc hcast2_0] at h1
      exact (Sum.inr_ne_inl h1).elim
    · have hcast2_L : i₂.castSucc.val ≠ L := by simp; omega
      rw [pathNode_mid q₂ i₂.castSucc hcast2_0 hcast2_L] at h1
      obtain ⟨rfl, hi⟩ := Prod.mk.inj (Sum.inr.inj h1)
      have hv : i₁.castSucc.val - 1 = i₂.castSucc.val - 1 := @congrArg (Fin (L - 1)) ℕ _ _ Fin.val hi
      have hpos1 : 1 ≤ i₁.val := by omega
      have hpos2 : 1 ≤ i₂.val := by simp only [Fin.val_castSucc] at hcast2_0; omega
      have hi_eq : i₁.val = i₂.val := by simp only [Fin.val_castSucc] at hv; omega
      exact Prod.ext rfl (Fin.ext hi_eq)

/-- Rooted tree decomposition structure (a rooted tree where every non-root node has a unique
parent of strictly smaller depth, hence connected and acyclic). -/
structure RootedTreeDecomp {V : Type} (adjG : V → V → Prop) (T : Type) where
  root : T
  parent : T → Option T
  depth : T → ℕ
  bag : T → Finset V
  parent_root : parent root = none
  parent_some_of_ne : ∀ t, t ≠ root → ∃ p, parent t = some p
  depth_parent : ∀ t p, parent t = some p → depth p < depth t
  cover_vert : ∀ v : V, ∃ t : T, v ∈ bag t
  cover_edge : ∀ u v : V, adjG u v → ∃ t : T, u ∈ bag t ∧ v ∈ bag t
  bag_connected : ∀ (v : V) (t₁ t₂ : T), v ∈ bag t₁ → v ∈ bag t₂ →
    Relation.ReflTransGen
      (fun a b => (parent a = some b ∨ parent b = some a) ∧ v ∈ bag a ∧ v ∈ bag b) t₁ t₂

/-- Parent map for the spider tree `Unit ⊕ (BipQ r k × Fin (L - 1))`. -/
def pathTreePar {r k L : ℕ} (t : Unit ⊕ (BipQ r k × Fin (L - 1))) :
    Option (Unit ⊕ (BipQ r k × Fin (L - 1))) :=
  match t with
  | Sum.inl () => none
  | Sum.inr (q, j) =>
      if _hj : j.val = 0 then some (Sum.inl ())
      else some (Sum.inr (q, ⟨j.val - 1, by omega⟩))

/-- Depth function for the spider tree. -/
def pathTreeDepth {r k L : ℕ} (t : Unit ⊕ (BipQ r k × Fin (L - 1))) : ℕ :=
  match t with
  | Sum.inl () => 0
  | Sum.inr (_, j) => j.val + 1

/-- Bag assignment for `G^path_{r,k,L}`. -/
def pathTreeBag {r k L : ℕ} (t : Unit ⊕ (BipQ r k × Fin (L - 1))) : Finset (PathV r k L) :=
  match t with
  | Sum.inl () => univ.image Sum.inl
  | Sum.inr (q, j) =>
      if _hj : j.val = 0 then {Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr (q, j)}
      else {Sum.inl q.1.1.2, Sum.inr (q, ⟨j.val - 1, by omega⟩), Sum.inr (q, j)}

/-- Explicit rooted tree decomposition of `G^path_{r,k,L}` of width at most `k` (`k ≥ 2`, `L ≥ 2`). -/
def pathTreeDecomp (r k L : ℕ) (hL : 2 ≤ L) :
    RootedTreeDecomp (pathAdj r k L) (Unit ⊕ (BipQ r k × Fin (L - 1))) where
  root := Sum.inl ()
  parent := pathTreePar
  depth := pathTreeDepth
  bag := pathTreeBag
  parent_root := rfl
  parent_some_of_ne := by
    intro t ht
    rcases t with ⟨⟩ | ⟨q, j⟩
    · exact (ht rfl).elim
    · by_cases hj : j.val = 0
      · exact ⟨Sum.inl (), by simp [pathTreePar, hj]⟩
      · exact ⟨Sum.inr (q, ⟨j.val - 1, by omega⟩), by simp [pathTreePar, hj]⟩
  depth_parent := by
    intro t p hp
    rcases t with ⟨⟩ | ⟨q, j⟩
    · simp [pathTreePar] at hp
    · by_cases hj : j.val = 0
      · simp only [pathTreePar, hj, ↓reduceDIte, Option.some.injEq] at hp
        subst hp; simp [pathTreeDepth]
      · simp only [pathTreePar, hj, ↓reduceDIte, Option.some.injEq] at hp
        subst hp; simp [pathTreeDepth]; omega
  cover_vert := by
    intro v
    rcases v with a | ⟨q, j⟩
    · exact ⟨Sum.inl (), mem_image_of_mem _ (mem_univ a)⟩
    · refine ⟨Sum.inr (q, j), ?_⟩
      by_cases hj : j.val = 0 <;> simp [pathTreeBag, hj]
  cover_edge := by
    have hdir : ∀ (q : BipQ r k) (i : Fin L),
        ∃ t : Unit ⊕ (BipQ r k × Fin (L - 1)),
          pathNode q i.castSucc ∈ pathTreeBag t ∧ pathNode q i.succ ∈ pathTreeBag t := by
      intro q i
      have hi_lt := i.isLt
      by_cases hi0 : i.val = 0
      · refine ⟨Sum.inr (q, ⟨0, by omega⟩), ?_, ?_⟩
        · rw [pathNode_zero q i.castSucc (by simp [hi0])]
          simp [pathTreeBag]
        · rw [pathNode_mid q i.succ (by simp) (by simp [hi0]; omega)]
          have hs : (⟨i.succ.val - 1, by simp only [Fin.val_succ]; omega⟩ : Fin (L - 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by simp [hi0])
          rw [hs]
          simp [pathTreeBag]
      · by_cases hiL : i.val + 1 = L
        · refine ⟨Sum.inr (q, ⟨L - 2, by omega⟩), ?_, ?_⟩
          · rw [pathNode_mid q i.castSucc (by simp [hi0]) (by simp; omega)]
            have hc : (⟨i.castSucc.val - 1, by simp only [Fin.val_castSucc]; omega⟩ : Fin (L - 1)) = ⟨L - 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hc]
            by_cases hL2 : L - 2 = 0 <;> simp [pathTreeBag, hL2]
          · rw [pathNode_last (by omega) q i.succ (by simp [hiL])]
            by_cases hL2 : L - 2 = 0 <;> simp [pathTreeBag, hL2]
        · refine ⟨Sum.inr (q, ⟨i.val, by omega⟩), ?_, ?_⟩
          · rw [pathNode_mid q i.castSucc (by simp [hi0]) (by simp; omega)]
            have hc : (⟨i.castSucc.val - 1, by simp only [Fin.val_castSucc]; omega⟩ : Fin (L - 1)) = ⟨i.val - 1, by omega⟩ :=
              Fin.ext (by simp)
            rw [hc]
            simp [pathTreeBag, hi0]
          · rw [pathNode_mid q i.succ (by simp) (by simp [hiL])]
            have hs : (⟨i.succ.val - 1, by simp only [Fin.val_succ]; omega⟩ : Fin (L - 1)) = ⟨i.val, by omega⟩ :=
              Fin.ext (by simp)
            rw [hs]
            simp [pathTreeBag, hi0]
    intro u v huv
    rcases huv with h | h
    · rcases mem_image.mp h with ⟨⟨q, i⟩, _, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hdir q i
    · rcases mem_image.mp h with ⟨⟨q, i⟩, _, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨t, h1, h2⟩ := hdir q i
      exact ⟨t, h2, h1⟩
  bag_connected := by
    intro v t₁ t₂ h₁ h₂
    let R := fun a b =>
      (pathTreePar a = some b ∨ pathTreePar b = some a) ∧ v ∈ pathTreeBag a ∧ v ∈ pathTreeBag b
    change Relation.ReflTransGen R t₁ t₂
    have hR_symm : ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact (Relation.ReflTransGen.single ⟨hstep.1.symm, hstep.2.2, hstep.2.1⟩).trans ih
    rcases v with a | ⟨q, j⟩
    · have hroot : Sum.inl a ∈ pathTreeBag (r := r) (k := k) (L := L) (Sum.inl ()) :=
        mem_image_of_mem _ (mem_univ a)
      have hclimb : ∀ (q' : BipQ r k) (m : ℕ) (hm : m < L - 1),
          Sum.inl a ∈ pathTreeBag (Sum.inr (q', ⟨m, hm⟩)) →
          Relation.ReflTransGen R (Sum.inr (q', ⟨m, hm⟩)) (Sum.inl ()) := by
        intro q' m
        induction m with
        | zero =>
          intro hm hmem
          refine Relation.ReflTransGen.single ⟨Or.inl ?_, hmem, hroot⟩
          simp [pathTreePar]
        | succ m ih =>
          intro hm hmem
          have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
          have hqa : a = q'.1.1.2 := by
            simp only [pathTreeBag, hm0, ↓reduceDIte, mem_insert, mem_singleton, Sum.inl.injEq,
              reduceCtorEq, or_false] at hmem
            exact hmem
          have hprev : Sum.inl a ∈ pathTreeBag (Sum.inr (q', (⟨m, by omega⟩ : Fin (L - 1)))) := by
            by_cases hm' : m = 0 <;> simp [pathTreeBag, hm', hqa]
          have hstep : R (Sum.inr (q', ⟨m + 1, hm⟩)) (Sum.inr (q', (⟨m, by omega⟩ : Fin (L - 1)))) := by
            refine ⟨Or.inl ?_, hmem, hprev⟩
            simp [pathTreePar]
          exact (Relation.ReflTransGen.single hstep).trans (ih (by omega) hprev)
      have hto : ∀ t, Sum.inl a ∈ pathTreeBag t → Relation.ReflTransGen R t (Sum.inl ()) := by
        intro t ht
        rcases t with ⟨⟩ | ⟨q', ⟨m, hm⟩⟩
        · exact Relation.ReflTransGen.refl
        · exact hclimb q' m hm ht
      exact (hto t₁ h₁).trans (hR_symm _ _ (hto t₂ h₂))
    · have hloc : ∀ t, Sum.inr (q, j) ∈ pathTreeBag t →
          t = Sum.inr (q, j) ∨ ∃ hj1 : j.val + 1 < L - 1, t = Sum.inr (q, ⟨j.val + 1, hj1⟩) := by
        intro t ht
        rcases t with ⟨⟩ | ⟨q', j'⟩
        · simp [pathTreeBag] at ht
        · by_cases hj' : j'.val = 0
          · simp only [pathTreeBag, hj', ↓reduceDIte, mem_insert, mem_singleton, reduceCtorEq,
              Sum.inr.injEq, Prod.mk.injEq, false_or] at ht
            obtain ⟨rfl, rfl⟩ := ht
            exact Or.inl rfl
          · simp only [pathTreeBag, hj', ↓reduceDIte, mem_insert, mem_singleton, reduceCtorEq,
              Sum.inr.injEq, Prod.mk.injEq, false_or] at ht
            rcases ht with ⟨rfl, hjeq⟩ | ⟨rfl, rfl⟩
            · have hv : j'.val = j.val + 1 := by
                have := congrArg Fin.val hjeq; simp at this; omega
              have hlt : j.val + 1 < L - 1 := by omega
              exact Or.inr ⟨hlt, congrArg Sum.inr (Prod.ext rfl (Fin.ext hv))⟩
            · exact Or.inl rfl
      have hstep_to_j : ∀ t, Sum.inr (q, j) ∈ pathTreeBag t →
          Relation.ReflTransGen R t (Sum.inr (q, j)) := by
        intro t ht
        rcases hloc t ht with rfl | ⟨hj1, rfl⟩
        · exact Relation.ReflTransGen.refl
        · have hjmem : Sum.inr (q, j) ∈ pathTreeBag (Sum.inr (q, j)) := by
            by_cases hj0 : j.val = 0 <;> simp [pathTreeBag, hj0]
          refine Relation.ReflTransGen.single ⟨Or.inl ?_, ht, hjmem⟩
          simp [pathTreePar]
      exact (hstep_to_j t₁ h₁).trans (hR_symm _ _ (hstep_to_j t₂ h₂))

/-- Theorem 2a: For every `k ≥ 2` and `L ≥ 2`, `G^path_{r,k,L}` has a rooted tree decomposition
of width at most `k` (all bags have size `≤ k + 1`). -/
theorem pathTreeDecomp_width (r k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) :
    ∀ t, ((pathTreeDecomp r k L hL).bag t).card ≤ k + 1 := by
  intro t
  rcases t with ⟨⟩ | ⟨q, j⟩
  · change (univ.image (Sum.inl : Fin (k + 1) → PathV r k L)).card ≤ k + 1
    calc (univ.image (Sum.inl : Fin (k + 1) → PathV r k L)).card
        ≤ (univ : Finset (Fin (k + 1))).card := card_image_le
      _ = k + 1 := by simp
  · change (pathTreeBag (Sum.inr (q, j))).card ≤ k + 1
    have h3 : ∀ a b c : PathV r k L, ({a, b, c} : Finset (PathV r k L)).card ≤ 3 := fun a b c => by
      calc ({a, b, c} : Finset (PathV r k L)).card
          ≤ ({b, c} : Finset (PathV r k L)).card + 1 := card_insert_le _ _
        _ ≤ ({c} : Finset (PathV r k L)).card + 1 + 1 := by
            have := card_insert_le b {c}; omega
        _ = 3 := by simp
    dsimp only [pathTreeBag]
    split_ifs <;> exact (h3 _ _ _).trans (by omega)

/-- Every matching of size `|M|` between two `r`-cliques forces both set differences between
their images to have size at most `r - |M|`. -/
theorem step_sdiff_card_le {V : Type} {r : ℕ} {W : Type} [DecidableEq W] {E : Finset (V × V)} {g : E → Matching r}
    {π : V × Fin r → W}
    (hfib : ∀ x y, π x = π y ↔ IdentRel E g x y)
    (hinj : ∀ (w : V) (i j : Fin r), π (w, i) = π (w, j) → i = j)
    {e : E} :
    ((univ.image (fun i : Fin r => π (e.1.1, i))) \
     (univ.image (fun j : Fin r => π (e.1.2, j)))).card ≤ r - (g e).size ∧
    ((univ.image (fun j : Fin r => π (e.1.2, j))) \
     (univ.image (fun i : Fin r => π (e.1.1, i)))).card ≤ r - (g e).size := by
  let A := univ.image (fun i : Fin r => π (e.1.1, i))
  let B := univ.image (fun j : Fin r => π (e.1.2, j))
  have hAc : A.card = r := by
    rw [card_image_of_injOn (fun i _ j _ h => hinj e.1.1 i j h)]; simp
  have hBc : B.card = r := by
    rw [card_image_of_injOn (fun i _ j _ h => hinj e.1.2 i j h)]; simp
  let L := (g e).pairs.image Prod.fst
  have hLc : L.card = (g e).size := card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hfst =>
    Prod.ext hfst ((g e).left_inj p₁ hp₁ p₂ hp₂ hfst)
  have hsub : L.image (fun i : Fin r => π (e.1.1, i)) ⊆ A ∩ B := by
    intro v hv
    rcases mem_image.mp hv with ⟨i, hiL, rfl⟩
    rcases mem_image.mp hiL with ⟨⟨i', j'⟩, hp, rfl⟩
    refine mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
    have heq : π (e.1.1, i') = π (e.1.2, j') :=
      (hfib _ _).mpr (Relation.EqvGen.rel _ _ ⟨e, Or.inl ⟨rfl, rfl, hp⟩⟩)
    rw [heq]
    exact mem_image_of_mem _ (mem_univ j')
  have hinter : (g e).size ≤ (A ∩ B).card := by
    have hc := card_le_card hsub
    rw [card_image_of_injOn (fun i _ j _ h => hinj e.1.1 i j h), hLc] at hc
    exact hc
  have h1 : (A \ B).card + (A ∩ B).card = r := by rw [card_sdiff_add_card_inter A B, hAc]
  have h2 : (B \ A).card + (A ∩ B).card = r := by
    rw [inter_comm A B, card_sdiff_add_card_inter B A, hBc]
  change (A \ B).card ≤ r - (g e).size ∧ (B \ A).card ≤ r - (g e).size
  exact ⟨by omega, by omega⟩

/-- Step 1 of Theorem 2: In ANY valid realizing assignment `g` of `K_{r*(k+1)}` on `G^path_{r,k,L}`
with `r = L * d`, `k ≥ 2`, `L ≥ 2`, `d ≥ 1`, and every edge matching size `≥ r - d`,
the partition blocks `B_r(P_0), ..., B_r(P_k)` map bijectively onto `Fin (r * (k + 1))`. -/
theorem path_parts_bijective {r k L d : ℕ} (hk : 2 ≤ k) (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hLd : L * d = r)
    {g : pathEdges r k L → Matching r}
    (hminM : ∀ e : pathEdges r k L, r - d ≤ (g e).size)
    {π : PathV r k L × Fin r → Fin (r * (k + 1))}
    (hfib : ∀ x y, π x = π y ↔ IdentRel (pathEdges r k L) g x y)
    (hsurj : ∀ u : Fin (r * (k + 1)), ∃ x, π x = u)
    (hinj : ∀ (w : PathV r k L) (i j : Fin r), π (w, i) = π (w, j) → i = j)
    (hcomp : ∀ u v : Fin (r * (k + 1)), u ≠ v → QuotientAdj π u v) :
    Function.Bijective (fun p : Fin (k + 1) × Fin r => π (Sum.inl p.1, p.2)) := by
  have hsurjP : Function.Surjective (fun p : Fin (k + 1) × Fin r => π (Sum.inl p.1, p.2)) := by
    intro u
    by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := hsurj u
    rcases x with ⟨a | ⟨q, j₀⟩, i₀⟩
    · exact hno (a, i₀) hx
    · have hnot_inl : ∀ (w : PathV r k L) (i : Fin r), π (w, i) = u → ∀ c, w ≠ Sum.inl c := by
        intro w i hwi c hc; subst hc; exact hno (c, i) hwi
      have hnode_inr : ∀ (q' : BipQ r k) (t : Fin (L + 1)) (i : Fin r),
          π (pathNode q' t, i) = u → ∃ j : Fin (L - 1), pathNode q' t = Sum.inr (q', j) := by
        intro q' t i hti
        by_cases h0 : t.val = 0
        · exact (hnot_inl _ i hti q'.1.1.1 (pathNode_zero q' t h0)).elim
        · by_cases hL' : t.val = L
          · exact (hnot_inl _ i hti q'.1.1.2 (pathNode_last (by omega) q' t hL')).elim
          · exact ⟨⟨t.val - 1, by omega⟩, pathNode_mid q' t h0 hL'⟩
      have hstep_same : ∀ a b, IdentStep (pathEdges r k L) g a b →
          π a = u → ((∃ j, a.1 = Sum.inr (q, j)) ↔ (∃ j, b.1 = Sum.inr (q, j))) := by
        intro a b hab hau
        have hbu : π b = u := ((hfib a b).mpr (Relation.EqvGen.rel _ _ hab)).symm.trans hau
        rcases hab with ⟨⟨e, he⟩, ⟨ha1, hb1, _⟩ | ⟨ha1, hb1, _⟩⟩
        · rcases mem_image.mp he with ⟨⟨q', i'⟩, _, heq⟩
          obtain ⟨he1, he2⟩ := Prod.mk.inj heq
          have ha' : a.1 = pathNode q' i'.castSucc := ha1.trans he1.symm
          have hb' : b.1 = pathNode q' i'.succ := hb1.trans he2.symm
          obtain ⟨ja, hja⟩ := hnode_inr q' i'.castSucc a.2 (ha' ▸ hau)
          obtain ⟨jb, hjb⟩ := hnode_inr q' i'.succ b.2 (hb' ▸ hbu)
          constructor
          · rintro ⟨j, hj⟩
            have hqq : q = q' := (Prod.mk.inj (Sum.inr.inj (hj.symm.trans (ha'.trans hja)))).1
            subst hqq; exact ⟨jb, hb'.trans hjb⟩
          · rintro ⟨j, hj⟩
            have hqq : q = q' := (Prod.mk.inj (Sum.inr.inj (hj.symm.trans (hb'.trans hjb)))).1
            subst hqq; exact ⟨ja, ha'.trans hja⟩
        · rcases mem_image.mp he with ⟨⟨q', i'⟩, _, heq⟩
          obtain ⟨he1, he2⟩ := Prod.mk.inj heq
          have ha' : a.1 = pathNode q' i'.succ := ha1.trans he2.symm
          have hb' : b.1 = pathNode q' i'.castSucc := hb1.trans he1.symm
          obtain ⟨ja, hja⟩ := hnode_inr q' i'.succ a.2 (ha' ▸ hau)
          obtain ⟨jb, hjb⟩ := hnode_inr q' i'.castSucc b.2 (hb' ▸ hbu)
          constructor
          · rintro ⟨j, hj⟩
            have hqq : q = q' := (Prod.mk.inj (Sum.inr.inj (hj.symm.trans (ha'.trans hja)))).1
            subst hqq; exact ⟨jb, hb'.trans hjb⟩
          · rintro ⟨j, hj⟩
            have hqq : q = q' := (Prod.mk.inj (Sum.inr.inj (hj.symm.trans (hb'.trans hjb)))).1
            subst hqq; exact ⟨ja, ha'.trans hja⟩
      have hsym : ∀ a b, IdentRel (pathEdges r k L) g a b →
          π a = u → ((∃ j, a.1 = Sum.inr (q, j)) ↔ (∃ j, b.1 = Sum.inr (q, j))) := by
        intro a b hab
        induction hab with
        | rel a b hs => intro hau; exact hstep_same a b hs hau
        | refl _ => intro _; exact Iff.rfl
        | symm a b hab' ih =>
          intro hbu
          have hau : π a = u := ((hfib a b).mpr hab').trans hbu
          exact (ih hau).symm
        | trans a b c hab' hbc' ih1 ih2 =>
          intro hau
          have hbu : π b = u := ((hfib a b).mpr hab').symm.trans hau
          exact (ih1 hau).trans (ih2 hbu)
      have hstay : ∀ y, IdentRel (pathEdges r k L) g (Sum.inr (q, j₀), i₀) y →
          ∃ j : Fin (L - 1), y.1 = Sum.inr (q, j) := fun y hy =>
        (hsym _ _ hy hx).mp ⟨j₀, rfl⟩
      let blk (j : Fin (L - 1)) : Finset (Fin (r * (k + 1))) :=
        univ.image (fun i : Fin r => π (Sum.inr (q, j), i))
      let Uq : Finset (Fin (r * (k + 1))) := (univ : Finset (Fin (L - 1))).biUnion blk
      have hall : (univ : Finset (Fin (r * (k + 1)))) ⊆ Uq := by
        intro v _
        by_cases hvu : v = u
        · subst hvu
          exact mem_biUnion.mpr ⟨j₀, mem_univ _, mem_image.mpr ⟨i₀, mem_univ _, hx⟩⟩
        · obtain ⟨_, w, i, j, hwi, hwj⟩ := hcomp u v (Ne.symm hvu)
          have hrel := (hfib _ _).mp (hx.trans hwi.symm)
          obtain ⟨jm, hjm⟩ := hstay (w, i) hrel
          simp only at hjm
          subst hjm
          exact mem_biUnion.mpr ⟨jm, mem_univ _, mem_image.mpr ⟨j, mem_univ _, hwj⟩⟩
      have hprefix : ∀ (m : ℕ) (hm : m < L - 1),
          ((univ.filter fun j : Fin (L - 1) => j.val ≤ m).biUnion blk).card ≤ r + m * d := by
        intro m
        induction m with
        | zero =>
          intro hm
          have hf : (univ.filter fun j : Fin (L - 1) => j.val ≤ 0) = {⟨0, hm⟩} := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
          rw [hf, singleton_biUnion]
          calc (blk ⟨0, hm⟩).card ≤ (univ : Finset (Fin r)).card := card_image_le
            _ = r := by simp
            _ = r + 0 * d := by simp
        | succ m ih =>
          intro hm
          let Sprev := univ.filter fun j : Fin (L - 1) => j.val ≤ m
          let Scur := univ.filter fun j : Fin (L - 1) => j.val ≤ m + 1
          have hsplit : Scur.biUnion blk = (Sprev.biUnion blk) ∪ blk ⟨m + 1, hm⟩ := by
            ext v
            simp only [mem_biUnion, mem_union, Scur, Sprev, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨j, hjle, hv⟩
              by_cases hj : j.val ≤ m
              · exact Or.inl ⟨j, hj, hv⟩
              · have hjeq : j = ⟨m + 1, hm⟩ := Fin.ext (show j.val = m + 1 by omega)
                subst hjeq; exact Or.inr hv
            · rintro (⟨j, hjle, hv⟩ | hv)
              · exact ⟨j, by omega, hv⟩
              · exact ⟨⟨m + 1, hm⟩, le_rfl, hv⟩
          have hstep_d : (blk ⟨m + 1, hm⟩ \ blk ⟨m, by omega⟩).card ≤ d := by
            let ei : Fin L := ⟨m + 1, by omega⟩
            have he1 : pathNode q ei.castSucc = Sum.inr (q, ⟨m, by omega⟩) := by
              rw [pathNode_mid q ei.castSucc (by simp [ei]) (by simp [ei]; omega)]
              exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp [ei])))
            have he2 : pathNode q ei.succ = Sum.inr (q, ⟨m + 1, hm⟩) := by
              rw [pathNode_mid q ei.succ (by simp) (by simp [ei]; omega)]
              exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp [ei])))
            have hsd := (step_sdiff_card_le hfib hinj (e := ⟨pathEdge q ei, pathEdge_mem q ei⟩)).2
            have hge := hminM ⟨pathEdge q ei, pathEdge_mem q ei⟩
            change ((univ.image fun j : Fin r => π (pathNode q ei.succ, j)) \
              (univ.image fun i : Fin r => π (pathNode q ei.castSucc, i))).card ≤
              r - (g ⟨pathEdge q ei, pathEdge_mem q ei⟩).size at hsd
            rw [he1, he2] at hsd
            exact hsd.trans (by omega)
          have hsub_diff : blk ⟨m + 1, hm⟩ \ (Sprev.biUnion blk) ⊆ blk ⟨m + 1, hm⟩ \ blk ⟨m, by omega⟩ := by
            intro v hv
            obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
            refine mem_sdiff.mpr ⟨hv1, fun hbm => hv2 ?_⟩
            exact mem_biUnion.mpr ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, le_rfl⟩, hbm⟩
          have hunion_le : ((Sprev.biUnion blk) ∪ blk ⟨m + 1, hm⟩).card ≤
              (Sprev.biUnion blk).card + (blk ⟨m + 1, hm⟩ \ (Sprev.biUnion blk)).card := by
            rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
          have hih := ih (by omega)
          have hdiff := (card_le_card hsub_diff).trans hstep_d
          rw [hsplit]
          calc ((Sprev.biUnion blk) ∪ blk ⟨m + 1, hm⟩).card
              ≤ (Sprev.biUnion blk).card + (blk ⟨m + 1, hm⟩ \ (Sprev.biUnion blk)).card := hunion_le
            _ ≤ (r + m * d) + d := Nat.add_le_add hih hdiff
            _ = r + (m + 1) * d := by ring
      have hUq_eq : Uq = (univ.filter fun j : Fin (L - 1) => j.val ≤ L - 2).biUnion blk := by
        dsimp only [Uq]
        congr 1; ext j
        have hj := j.isLt
        simp only [mem_univ, mem_filter, true_and, true_iff]; omega
      have hUq_le : Uq.card ≤ r + (L - 2) * d := by
        rw [hUq_eq]; exact hprefix (L - 2) (by omega)
      have hcard := (card_le_card hall).trans hUq_le
      simp only [card_univ, Fintype.card_fin] at hcard
      have hbound : r + (L - 2) * d < r * (k + 1) := by
        have h1 : (L - 2) * d + 2 * d = L * d := by
          have : L - 2 + 2 = L := by omega
          calc (L - 2) * d + 2 * d = (L - 2 + 2) * d := by ring
            _ = L * d := by rw [this]
        nlinarith
      omega
  have hcard_eq : Fintype.card (Fin (k + 1) × Fin r) = Fintype.card (Fin (r * (k + 1))) := by
    simp [mul_comm]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurjP, hcard_eq⟩

/-- Step 2 of Theorem 2: On EVERY realizing valid assignment `g` of `K_{r*(k+1)}` on `G^path_{r,k,L}`
with `r = L * d` and every matching size `≥ s = r - d`, EVERY edge has matching size EXACTLY `s`! -/
theorem path_all_edges_exact_s {r k L d : ℕ} (hk : 2 ≤ k) (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hLd : L * d = r)
    {g : pathEdges r k L → Matching r}
    (hminM : ∀ e : pathEdges r k L, r - d ≤ (g e).size)
    (hreal : RealizesKn (pathEdges r k L) g (r * (k + 1)))
    (e : pathEdges r k L) :
    (g e).size = r - d := by
  obtain ⟨π, hfib, hsurj, hinj, hcomp⟩ := hreal
  have hbij := path_parts_bijective hk hL hd hLd hminM hfib hsurj hinj hcomp
  rcases mem_image.mp e.2 with ⟨⟨q, i₀⟩, _, heq⟩
  have he_eq : e = ⟨pathEdge q i₀, pathEdge_mem q i₀⟩ := Subtype.ext heq.symm
  rw [he_eq]
  let A (t : Fin (L + 1)) : Finset (Fin (r * (k + 1))) :=
    univ.image (fun j : Fin r => π (pathNode q t, j))
  have hA0_card : (A ⟨0, by omega⟩).card = r := by
    rw [card_image_of_injOn (fun i _ j _ h => hinj _ i j h)]; simp
  have hdisj0L : Disjoint (A ⟨0, by omega⟩) (A ⟨L, by omega⟩) := by
    refine disjoint_left.mpr fun v hv0 hvL => ?_
    rcases mem_image.mp hv0 with ⟨j₁, _, rfl⟩
    rcases mem_image.mp hvL with ⟨j₂, _, h2⟩
    have h0 : pathNode (L := L) q ⟨0, by omega⟩ = Sum.inl q.1.1.1 := pathNode_zero q _ rfl
    have hL' : pathNode (L := L) q ⟨L, by omega⟩ = Sum.inl q.1.1.2 := pathNode_last (by omega) q _ rfl
    rw [h0, hL'] at h2
    have hpeq := hbij.1 (a₁ := (q.1.1.2, j₂)) (a₂ := (q.1.1.1, j₁)) h2
    exact ne_of_lt q.1.2 (Prod.mk.inj hpeq).1.symm
  have hstep : ∀ i : Fin L,
      (A ⟨0, by omega⟩ ∩ A i.castSucc).card ≤
        (A ⟨0, by omega⟩ ∩ A i.succ).card + (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size) := by
    intro i
    have hsub : A ⟨0, by omega⟩ ∩ A i.castSucc ⊆
        (A ⟨0, by omega⟩ ∩ A i.succ) ∪ (A i.castSucc \ A i.succ) := by
      intro v hv
      obtain ⟨hv0, hvc⟩ := mem_inter.mp hv
      by_cases hvs : v ∈ A i.succ
      · exact mem_union_left _ (mem_inter.mpr ⟨hv0, hvs⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hvc, hvs⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hsd := (step_sdiff_card_le hfib hinj (e := ⟨pathEdge q i, pathEdge_mem q i⟩)).1
    exact hc.trans (Nat.add_le_add_left hsd _)
  have htele : ∀ (m : ℕ) (hm : m ≤ L),
      r ≤ (A ⟨0, by omega⟩ ∩ A ⟨m, by omega⟩).card +
        ∑ i ∈ univ.filter (fun i : Fin L => i.val < m), (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hempty : (univ.filter fun i : Fin L => i.val < 0) = ∅ := by ext i; simp
      rw [hempty, sum_empty, add_zero, inter_self, hA0_card]
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hs := hstep ⟨m, by omega⟩
      have hfilt : (univ.filter fun i : Fin L => i.val < m + 1) =
          insert ⟨m, by omega⟩ (univ.filter fun i : Fin L => i.val < m) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨m, by omega⟩ : Fin L) ∉ univ.filter (fun i : Fin L => i.val < m) := by
        simp
      rw [hfilt, sum_insert hnotmem]
      change (A ⟨0, by omega⟩ ∩ A ⟨m, by omega⟩).card ≤
        (A ⟨0, by omega⟩ ∩ A ⟨m + 1, by omega⟩).card +
        (r - (g ⟨pathEdge q ⟨m, by omega⟩, pathEdge_mem q ⟨m, by omega⟩⟩).size) at hs
      omega
  have hfull := htele L le_rfl
  have hinterL : (A ⟨0, by omega⟩ ∩ A ⟨L, by omega⟩).card = 0 := by
    rw [disjoint_iff_inter_eq_empty.mp hdisj0L, card_empty]
  have hfiltL : (univ.filter fun i : Fin L => i.val < L) = univ := by
    ext i; simp
  rw [hinterL, zero_add, hfiltL] at hfull
  have hterm_le : ∀ i : Fin L, r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size ≤ d := fun i => by
    have := hminM ⟨pathEdge q i, pathEdge_mem q i⟩; omega
  have hsum_le : (∑ i : Fin L, (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size)) ≤ ∑ _i : Fin L, d :=
    sum_le_sum fun i _ => hterm_le i
  have hsum_d : (∑ _i : Fin L, d) = r := by simp [hLd]
  have hsum_eq : (∑ i : Fin L, (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size)) = ∑ _i : Fin L, d :=
    le_antisymm hsum_le (hsum_d.symm ▸ hfull)
  have hall_eq : r - (g ⟨pathEdge q i₀, pathEdge_mem q i₀⟩).size = d := by
    by_contra hne
    have hlt : r - (g ⟨pathEdge q i₀, pathEdge_mem q i₀⟩).size < d :=
      lt_of_le_of_ne (hterm_le i₀) hne
    have hstrict := sum_lt_sum (fun i _ => hterm_le i) ⟨i₀, mem_univ _, hlt⟩
    exact ne_of_lt hstrict hsum_eq
  have hle_r := (g ⟨pathEdge q i₀, pathEdge_mem q i₀⟩).size_le
  omega

/-- Canonical label map along path `q`: at step `t`, ports `< r - t*d` hold `P_a` (shifted by `u`)
and ports `≥ r - t*d` hold `P_b` (shifted by `v`). -/
def pathCanonLabel {r k L d : ℕ} (q : BipQ r k) (t : Fin (L + 1)) (i : Fin r) :
    Fin r × Fin (k + 1) :=
  if _h0 : t.val = 0 then (i, q.1.1.1)
  else if _hL : t.val = L then (i, q.1.1.2)
  else if i.val < r - t.val * d then (finShift q.2.1 i.val, q.1.1.1)
  else (finShift q.2.2 (i.val - (r - t.val * d)), q.1.1.2)

theorem pathCanonLabel_zero {r k L d : ℕ} (q : BipQ r k) (t : Fin (L + 1)) (h0 : t.val = 0) (i : Fin r) :
    pathCanonLabel (d := d) q t i = (i, q.1.1.1) := by
  simp [pathCanonLabel, h0]

theorem pathCanonLabel_last {r k L d : ℕ} (hL : 1 ≤ L) (q : BipQ r k) (t : Fin (L + 1)) (ht : t.val = L) (i : Fin r) :
    pathCanonLabel (d := d) q t i = (i, q.1.1.2) := by
  have h0 : t.val ≠ 0 := by omega
  rw [pathCanonLabel, dif_neg h0, dif_pos ht]

theorem pathCanonLabel_mid {r k L d : ℕ} (q : BipQ r k) (t : Fin (L + 1)) (h0 : t.val ≠ 0) (hL : t.val ≠ L) (i : Fin r) :
    pathCanonLabel (d := d) q t i =
      if i.val < r - t.val * d then (finShift q.2.1 i.val, q.1.1.1)
      else (finShift q.2.2 (i.val - (r - t.val * d)), q.1.1.2) := by
  simp [pathCanonLabel, h0, hL]

theorem pathCanonLabel_inj {r k L d : ℕ} (hL : 1 ≤ L) (q : BipQ r k) (t : Fin (L + 1)) :
    Function.Injective (pathCanonLabel (d := d) q t) := by
  intro i j hij
  by_cases h0 : t.val = 0
  · rw [pathCanonLabel_zero q t h0, pathCanonLabel_zero q t h0] at hij
    exact (Prod.mk.inj hij).1
  · by_cases htL : t.val = L
    · rw [pathCanonLabel_last hL q t htL, pathCanonLabel_last hL q t htL] at hij
      exact (Prod.mk.inj hij).1
    · rw [pathCanonLabel_mid q t h0 htL, pathCanonLabel_mid q t h0 htL] at hij
      by_cases hi : i.val < r - t.val * d <;> by_cases hj : j.val < r - t.val * d
      · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at hij
        exact Fin.ext (finShift_inj q.2.1 i.isLt j.isLt hij.1)
      · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at hij
        exact (ne_of_lt q.1.2 hij.2).elim
      · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at hij
        exact (ne_of_lt q.1.2 hij.2.symm).elim
      · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at hij
        have h1 : i.val - (r - t.val * d) < r := by have := i.isLt; omega
        have h2 : j.val - (r - t.val * d) < r := by have := j.isLt; omega
        have hd := finShift_inj q.2.2 h1 h2 hij.1
        exact Fin.ext (show i.val = j.val by omega)

/-- The canonical matching on edge `(q, t)` identifying ports with equal `pathCanonLabel`. -/
def pathStepMatch {r k L d : ℕ} (hL : 1 ≤ L) (q : BipQ r k) (t : Fin L) : Matching r where
  pairs := univ.filter fun p : Fin r × Fin r =>
    pathCanonLabel (d := d) q t.castSucc p.1 = pathCanonLabel (d := d) q t.succ p.2
  left_inj := by
    intro p₁ hp₁ p₂ hp₂ hfst
    have h1 := (mem_filter.mp hp₁).2
    have h2 := (mem_filter.mp hp₂).2
    rw [hfst] at h1
    exact pathCanonLabel_inj hL q t.succ (h1.symm.trans h2)
  right_inj := by
    intro p₁ hp₁ p₂ hp₂ hsnd
    have h1 := (mem_filter.mp hp₁).2
    have h2 := (mem_filter.mp hp₂).2
    rw [hsnd] at h1
    exact pathCanonLabel_inj hL q t.castSucc (h1.trans h2.symm)

theorem finShift_surj {r : ℕ} (u : Fin r) : Function.Surjective (fun i : Fin r => finShift u i.val) := by
  intro w
  have hrpos : 0 < r := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 u)
  refine ⟨⟨(w.val + r - u.val) % r, Nat.mod_lt _ hrpos⟩, ?_⟩
  apply Fin.ext
  simp only [finShift]
  have hw := w.isLt; have hu := u.isLt
  rw [Nat.add_mod_mod, show u.val + (w.val + r - u.val) = w.val + r by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hw]

theorem pathStepMatch_size {r k L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) (hLd : L * d = r)
    (q : BipQ r k) (t : Fin L) :
    (pathStepMatch (d := d) (by omega) q t).size = r - d := by
  have hL1 : 1 ≤ L := by omega
  let f1 := pathCanonLabel (d := d) q t.castSucc
  let f2 := pathCanonLabel (d := d) q t.succ
  have hinj1 := pathCanonLabel_inj (d := d) hL1 q t.castSucc
  have hinj2 := pathCanonLabel_inj (d := d) hL1 q t.succ
  have hcard_eq : (pathStepMatch (d := d) hL1 q t).size =
      ((univ.image f1) ∩ (univ.image f2)).card := by
    unfold Matching.size pathStepMatch
    have hmap : ((univ.filter fun p : Fin r × Fin r => f1 p.1 = f2 p.2).image fun p => f1 p.1) =
        (univ.image f1) ∩ (univ.image f2) := by
      ext z
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter]
      constructor
      · rintro ⟨⟨i, j⟩, hij, rfl⟩
        exact ⟨⟨i, rfl⟩, ⟨j, hij.symm⟩⟩
      · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
        exact ⟨(i, j), hj.symm, rfl⟩
    rw [← hmap]
    refine (card_image_of_injOn ?_).symm
    intro p₁ hp₁ p₂ hp₂ hfeq
    have h1 : p₁.1 = p₂.1 := hinj1 hfeq
    have h2 : p₁.2 = p₂.2 := hinj2 ((mem_filter.mp hp₁).2.symm.trans (hfeq.trans (mem_filter.mp hp₂).2))
    exact Prod.ext h1 h2
  rw [hcard_eq]
  have himg_desc : ∀ s : Fin (L + 1),
      univ.image (pathCanonLabel (d := d) q s) =
        ((univ.filter fun i : Fin r => i.val < r - s.val * d).image fun i => (finShift q.2.1 i.val, q.1.1.1)) ∪
        ((univ.filter fun i : Fin r => i.val < s.val * d).image fun i => (finShift q.2.2 i.val, q.1.1.2)) := by
    intro s
    ext ⟨w, c⟩
    simp only [mem_image, mem_univ, true_and, mem_union, mem_filter]
    by_cases hs0 : s.val = 0
    · simp only [pathCanonLabel_zero q s hs0, hs0, zero_mul, Nat.sub_zero, Nat.not_lt_zero,
        false_and, exists_false, or_false, Prod.mk.injEq]
      constructor
      · rintro ⟨i, rfl, rfl⟩
        obtain ⟨j, hj⟩ := finShift_surj q.2.1 i
        exact ⟨j, j.isLt, hj, rfl⟩
      · rintro ⟨i, _, rfl, rfl⟩
        exact ⟨finShift q.2.1 i.val, rfl, rfl⟩
    · by_cases hsL : s.val = L
      · simp only [pathCanonLabel_last hL1 q s hsL, hsL, hLd, Nat.sub_self, Nat.not_lt_zero,
          false_and, exists_false, false_or, Prod.mk.injEq]
        constructor
        · rintro ⟨i, rfl, rfl⟩
          obtain ⟨j, hj⟩ := finShift_surj q.2.2 i
          exact ⟨j, j.isLt, hj, rfl⟩
        · rintro ⟨i, _, rfl, rfl⟩
          exact ⟨finShift q.2.2 i.val, rfl, rfl⟩
      · have hsle : s.val * d ≤ r := by
          have : s.val ≤ L := by omega
          calc s.val * d ≤ L * d := Nat.mul_le_mul_right d this
            _ = r := hLd
        constructor
        · rintro ⟨i, hi⟩
          rw [pathCanonLabel_mid q s hs0 hsL] at hi
          by_cases hlt : i.val < r - s.val * d
          · simp only [hlt, ↓reduceIte] at hi
            exact Or.inl ⟨i, hlt, hi⟩
          · simp only [hlt, ↓reduceIte] at hi
            have hi_lt : i.val < r := i.isLt
            exact Or.inr ⟨⟨i.val - (r - s.val * d), by omega⟩, by dsimp; omega, hi⟩
        · rintro (⟨i, hi, heq⟩ | ⟨i, hi, heq⟩)
          · refine ⟨i, ?_⟩
            rw [pathCanonLabel_mid q s hs0 hsL]
            simp [hi, heq]
          · refine ⟨⟨i.val + (r - s.val * d), by omega⟩, ?_⟩
            rw [pathCanonLabel_mid q s hs0 hsL]
            have hnlt : ¬ i.val + (r - s.val * d) < r - s.val * d := by omega
            have hsub : i.val + (r - s.val * d) - (r - s.val * d) = i.val := by omega
            simp [hnlt, hsub, heq]
  rw [himg_desc t.castSucc, himg_desc t.succ]
  have ht1le : (t.val + 1) * d ≤ r := by
    have : t.val + 1 ≤ L := t.isLt
    calc (t.val + 1) * d ≤ L * d := Nat.mul_le_mul_right d this
      _ = r := hLd
  have htle : t.val * d ≤ r := by nlinarith
  have hsub_le : r - (t.val + 1) * d ≤ r - t.val * d := by
    have : t.val * d ≤ (t.val + 1) * d := by nlinarith
    omega
  have hinter_eq :
      (((univ.filter fun i : Fin r => i.val < r - t.castSucc.val * d).image fun i => (finShift q.2.1 i.val, q.1.1.1)) ∪
       ((univ.filter fun i : Fin r => i.val < t.castSucc.val * d).image fun i => (finShift q.2.2 i.val, q.1.1.2))) ∩
      (((univ.filter fun i : Fin r => i.val < r - t.succ.val * d).image fun i => (finShift q.2.1 i.val, q.1.1.1)) ∪
       ((univ.filter fun i : Fin r => i.val < t.succ.val * d).image fun i => (finShift q.2.2 i.val, q.1.1.2))) =
      ((univ.filter fun i : Fin r => i.val < r - (t.val + 1) * d).image fun i => (finShift q.2.1 i.val, q.1.1.1)) ∪
      ((univ.filter fun i : Fin r => i.val < t.val * d).image fun i => (finShift q.2.2 i.val, q.1.1.2)) := by
    ext ⟨w, c⟩
    simp only [mem_inter, mem_union, mem_image, mem_filter, mem_univ, true_and, Fin.val_castSucc,
      Fin.val_succ, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i₁, hi₁, hw₁, rfl⟩ | ⟨i₁, hi₁, hw₁, rfl⟩, ⟨i₂, hi₂, hw₂, hc₂⟩ | ⟨i₂, hi₂, hw₂, hc₂⟩⟩
      · exact Or.inl ⟨i₂, hi₂, hw₂, rfl⟩
      · exact (ne_of_lt q.1.2 hc₂.symm).elim
      · exact (ne_of_lt q.1.2 hc₂).elim
      · exact Or.inr ⟨i₁, hi₁, hw₁, rfl⟩
    · rintro (⟨i, hi, hw, rfl⟩ | ⟨i, hi, hw, rfl⟩)
      · exact ⟨Or.inl ⟨i, lt_of_lt_of_le hi hsub_le, hw, rfl⟩, Or.inl ⟨i, hi, hw, rfl⟩⟩
      · exact ⟨Or.inr ⟨i, hi, hw, rfl⟩, Or.inr ⟨i, by nlinarith, hw, rfl⟩⟩
  rw [hinter_eq]
  have hdisjAB : Disjoint
      ((univ.filter fun i : Fin r => i.val < r - (t.val + 1) * d).image fun i => (finShift q.2.1 i.val, q.1.1.1))
      ((univ.filter fun i : Fin r => i.val < t.val * d).image fun i => (finShift q.2.2 i.val, q.1.1.2)) := by
    refine disjoint_left.mpr fun z hz1 hz2 => ?_
    rcases mem_image.mp hz1 with ⟨_, _, rfl⟩
    rcases mem_image.mp hz2 with ⟨_, _, h2⟩
    exact ne_of_lt q.1.2 (Prod.mk.inj h2).2.symm
  rw [card_union_of_disjoint hdisjAB,
    card_image_of_injOn (fun a _ b _ h => Fin.ext (finShift_inj q.2.1 a.isLt b.isLt (Prod.mk.inj h).1)),
    card_image_of_injOn (fun a _ b _ h => Fin.ext (finShift_inj q.2.2 a.isLt b.isLt (Prod.mk.inj h).1)),
    card_fin_lt r (r - (t.val + 1) * d) (by omega),
    card_fin_lt r (t.val * d) htle]
  have hmul : (t.val + 1) * d = t.val * d + d := by ring
  omega

/-- Canonical assignment `g*` on `G^path_{r,k,L}` using `pathStepMatch` on every edge. -/
noncomputable def pathCanonAssign {r k L d : ℕ} (hL : 1 ≤ L) :
    pathEdges r k L → Matching r := fun e =>
  let p := Classical.choose (mem_image.mp e.2)
  pathStepMatch (d := d) hL p.1 p.2

theorem pathCanonAssign_eq {r k L d : ℕ} (hL : 2 ≤ L) (q : BipQ r k) (t : Fin L) :
    pathCanonAssign (d := d) (by omega) ⟨pathEdge q t, pathEdge_mem q t⟩ =
      pathStepMatch (d := d) (by omega) q t := by
  unfold pathCanonAssign
  have hp : Classical.choose (mem_image.mp (pathEdge_mem (r := r) (k := k) (L := L) q t)) = (q, t) :=
    pathEdge_inj hL (Classical.choose_spec (mem_image.mp (pathEdge_mem q t))).2
  rw [hp]

/-- Step 4 of Theorem 2: `pathCanonAssign` is valid and realizes `K_{r*(k+1)}`. -/
theorem path_canonical_realizes {r k L d : ℕ} {S : Finset ℕ}
    (hL : 2 ≤ L) (hd : 1 ≤ d) (hLd : L * d = r)
    (hmin_mem : r - d ∈ S) (hmin : ∀ x ∈ S, r - d ≤ x) :
    ValidAssignment S (pathEdges r k L) (pathCanonAssign (d := d) (by omega)) ∧
    RealizesKn (pathEdges r k L) (pathCanonAssign (d := d) (by omega)) (r * (k + 1)) := by
  have hL1 : 1 ≤ L := by omega
  have hrpos : 0 < r := by nlinarith
  have hspos : 1 ≤ r - d := by
    have : 2 * d ≤ L * d := Nat.mul_le_mul_right d hL
    omega
  let g := pathCanonAssign (r := r) (k := k) (L := L) (d := d) hL1
  have hval : ValidAssignment S (pathEdges r k L) g := by
    rintro ⟨e, he⟩
    rcases mem_image.mp he with ⟨⟨q, t⟩, _, rfl⟩
    change alpha S (pathCanonAssign (d := d) hL1 ⟨pathEdge q t, pathEdge_mem q t⟩).size ≠ 0
    rw [pathCanonAssign_eq hL, pathStepMatch_size hL hd hLd, alpha_min_eq_one hmin_mem hmin]
    decide
  let enc : Fin r × Fin (k + 1) ≃ Fin (r * (k + 1)) := finProdFinEquiv
  let π : PathV r k L × Fin r → Fin (r * (k + 1)) := fun ⟨w, i⟩ =>
    match w with
    | Sum.inl a => enc (i, a)
    | Sum.inr (q, j) => enc (pathCanonLabel (L := L) (d := d) q ⟨j.val + 1, by have := j.isLt; omega⟩ i)
  have hπ_node : ∀ (q : BipQ r k) (t : Fin (L + 1)) (i : Fin r),
      π (pathNode q t, i) = enc (pathCanonLabel (d := d) q t i) := by
    intro q t i
    by_cases h0 : t.val = 0
    · rw [pathNode_zero q t h0, pathCanonLabel_zero q t h0]
    · by_cases htL : t.val = L
      · rw [pathNode_last hL1 q t htL, pathCanonLabel_last hL1 q t htL]
      · rw [pathNode_mid q t h0 htL]
        have htlt := t.isLt
        have hteq : (⟨t.val - 1 + 1, by omega⟩ : Fin (L + 1)) = t := Fin.ext (by dsimp; omega)
        dsimp only [π]
        rw [hteq]
  have hstep_eq : ∀ x y, IdentStep (pathEdges r k L) g x y → π x = π y := by
    rintro ⟨wx, ix⟩ ⟨wy, iy⟩ ⟨⟨e, he⟩, ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩⟩
    · rcases mem_image.mp he with ⟨⟨q, t⟩, _, rfl⟩
      simp only at h1 h2; subst h1; subst h2
      change (ix, iy) ∈ (pathCanonAssign (d := d) hL1 ⟨pathEdge q t, pathEdge_mem q t⟩).pairs at hm
      rw [pathCanonAssign_eq hL] at hm
      have hl := (mem_filter.mp hm).2
      change π (pathNode q t.castSucc, ix) = π (pathNode q t.succ, iy)
      rw [hπ_node, hπ_node, hl]
    · rcases mem_image.mp he with ⟨⟨q, t⟩, _, rfl⟩
      simp only at h1 h2; subst h1; subst h2
      change (iy, ix) ∈ (pathCanonAssign (d := d) hL1 ⟨pathEdge q t, pathEdge_mem q t⟩).pairs at hm
      rw [pathCanonAssign_eq hL] at hm
      have hl := (mem_filter.mp hm).2
      change π (pathNode q t.succ, ix) = π (pathNode q t.castSucc, iy)
      rw [hπ_node, hπ_node, hl.symm]
  have hto_part : ∀ (q : BipQ r k) (t : Fin (L + 1)) (i : Fin r),
      IdentRel (pathEdges r k L) g (pathNode q t, i)
        (Sum.inl (pathCanonLabel (d := d) q t i).2, (pathCanonLabel (d := d) q t i).1) := by
    intro q t i
    have hstep_edge : ∀ (s : Fin L) (i₁ i₂ : Fin r),
        pathCanonLabel (d := d) q s.castSucc i₁ = pathCanonLabel (d := d) q s.succ i₂ →
        IdentRel (pathEdges r k L) g (pathNode q s.castSucc, i₁) (pathNode q s.succ, i₂) := by
      intro s i₁ i₂ hl
      refine Relation.EqvGen.rel _ _ ⟨⟨pathEdge q s, pathEdge_mem q s⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩
      simp only [g, pathCanonAssign_eq hL, pathStepMatch, mem_filter, mem_univ, true_and]
      exact hl
    by_cases h0 : t.val = 0
    · rw [pathNode_zero q t h0, pathCanonLabel_zero q t h0]
      exact Relation.EqvGen.refl _
    · by_cases htL : t.val = L
      · rw [pathNode_last hL1 q t htL, pathCanonLabel_last hL1 q t htL]
        exact Relation.EqvGen.refl _
      · by_cases hlt : i.val < r - t.val * d
        · have hl_eq : pathCanonLabel (d := d) q t i = (finShift q.2.1 i.val, q.1.1.1) := by
            rw [pathCanonLabel_mid q t h0 htL]; simp [hlt]
          rw [hl_eq]
          have hdown : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hsL : s < L), i.val < r - s * d →
              IdentRel (pathEdges r k L) g (pathNode q ⟨s, by omega⟩, i)
                (Sum.inl q.1.1.1, finShift q.2.1 i.val) := by
            intro s
            induction s with
            | zero => intro hs1; omega
            | succ m ih =>
              intro _ hsL hmi
              by_cases hm0 : m = 0
              · subst hm0
                have hmi' : i.val < r - d := by simpa using hmi
                have hstep0 := hstep_edge ⟨0, by omega⟩ (finShift q.2.1 i.val) i (by
                  rw [pathCanonLabel_zero q _ rfl, pathCanonLabel_mid q _ (by simp) (by simp; omega)]
                  simp only [Fin.val_succ, zero_add, one_mul, hmi', ↓reduceIte])
                rw [pathNode_zero q _ rfl] at hstep0
                exact Relation.EqvGen.symm _ _ hstep0
              · have hmi_prev : i.val < r - m * d := by
                  have : m * d ≤ (m + 1) * d := by nlinarith
                  omega
                have hstep_m := hstep_edge ⟨m, by omega⟩ i i (by
                  rw [pathCanonLabel_mid q _ (by simp [hm0]) (by simp; omega),
                    pathCanonLabel_mid q _ (by simp) (by simp; omega)]
                  simp only [Fin.val_castSucc, Fin.val_succ, hmi_prev, hmi, ↓reduceIte])
                exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hstep_m)
                  (ih (by omega) (by omega) hmi_prev)
          exact hdown t.val (by omega) (by omega) hlt
        · have htle : t.val * d ≤ r := by
            calc t.val * d ≤ L * d := Nat.mul_le_mul_right d (by omega)
              _ = r := hLd
          have hm_lt : i.val - (r - t.val * d) < t.val * d := by have := i.isLt; omega
          set m := i.val - (r - t.val * d)
          have hl_eq : pathCanonLabel (d := d) q t i = (finShift q.2.2 m, q.1.1.2) := by
            rw [pathCanonLabel_mid q t h0 htL]; simp [hlt, m]
          rw [hl_eq]
          have hup : ∀ (rem : ℕ) (s : ℕ) (hrem : s + rem = L) (hs1 : 1 ≤ s) (hsL : s < L)
              (hm : m < s * d),
              IdentRel (pathEdges r k L) g
                (pathNode q ⟨s, by omega⟩, ⟨m + (r - s * d), by
                  have : s * d ≤ r := by
                    calc s * d ≤ L * d := Nat.mul_le_mul_right d (by omega)
                      _ = r := hLd
                  omega⟩)
                (Sum.inl q.1.1.2, finShift q.2.2 m) := by
            intro rem
            induction rem with
            | zero => intro s hrem _ hsL; omega
            | succ rem ih =>
              intro s hrem hs1 hsL hm
              have hsle : s * d ≤ r := by
                calc s * d ≤ L * d := Nat.mul_le_mul_right d (by omega)
                  _ = r := hLd
              let i_s : Fin r := ⟨m + (r - s * d), by omega⟩
              have hlab_s : pathCanonLabel (L := L) (d := d) q ⟨s, by omega⟩ i_s = (finShift q.2.2 m, q.1.1.2) := by
                rw [pathCanonLabel_mid q _ (by dsimp; omega) (by dsimp; omega)]
                have hnlt : ¬ i_s.val < r - s * d := by simp [i_s]
                have hsub : i_s.val - (r - s * d) = m := by simp [i_s]
                simp [hnlt, hsub]
              by_cases hrem0 : rem = 0
              · subst hrem0
                have hs1L : s + 1 = L := by omega
                have hstep_end := hstep_edge ⟨s, by omega⟩ i_s (finShift q.2.2 m) (by
                  have h1 : (⟨s, by omega⟩ : Fin L).castSucc = ⟨s, by omega⟩ := rfl
                  have h2 : (⟨s, by omega⟩ : Fin L).succ = ⟨L, by omega⟩ := Fin.ext (by simp [hs1L])
                  rw [h1, h2, hlab_s, pathCanonLabel_last hL1 q _ rfl])
                have hnodeL : pathNode q (⟨s, by omega⟩ : Fin L).succ = Sum.inl q.1.1.2 :=
                  pathNode_last hL1 q _ (by simp [hs1L])
                rw [hnodeL] at hstep_end
                exact hstep_end
              · have hs1le : (s + 1) * d ≤ r := by
                  calc (s + 1) * d ≤ L * d := Nat.mul_le_mul_right d (by omega)
                    _ = r := hLd
                have hm1 : m < (s + 1) * d := by nlinarith
                let i_next : Fin r := ⟨m + (r - (s + 1) * d), by omega⟩
                have hlab_next : pathCanonLabel (L := L) (d := d) q ⟨s + 1, by omega⟩ i_next =
                    (finShift q.2.2 m, q.1.1.2) := by
                  rw [pathCanonLabel_mid q _ (by dsimp; omega) (by dsimp; omega)]
                  have hnlt : ¬ i_next.val < r - (s + 1) * d := by simp [i_next]
                  have hsub : i_next.val - (r - (s + 1) * d) = m := by simp [i_next]
                  simp [hnlt, hsub]
                have hstep_mid := hstep_edge ⟨s, by omega⟩ i_s i_next (hlab_s.trans hlab_next.symm)
                exact Relation.EqvGen.trans _ _ _ hstep_mid
                  (ih (s + 1) (by omega) (by omega) (by omega) hm1)
          have htlt := t.isLt
          have hi_eq : i = ⟨m + (r - t.val * d), by omega⟩ := Fin.ext (by simp [m]; omega)
          have hres := hup (L - t.val) t.val (by omega) (by omega) (by omega) hm_lt
          simpa [← hi_eq] using hres
  have hreal : RealizesKn (pathEdges r k L) g (r * (k + 1)) := by
    refine ⟨π, ?_, ?_, ?_, ?_⟩
    · intro x y
      have hrel_eq : ∀ u v, IdentRel (pathEdges r k L) g u v → π u = π v := fun u v hr => by
        induction hr with
        | rel u v hs => exact hstep_eq u v hs
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hto_any : ∀ z : PathV r k L × Fin r,
          ∃ (a : Fin (k + 1)) (j : Fin r), IdentRel (pathEdges r k L) g z (Sum.inl a, j) := by
        rintro ⟨a | ⟨q, j⟩, i⟩
        · exact ⟨a, i, Relation.EqvGen.refl _⟩
        · have hjlt := j.isLt
          have hnode : pathNode q ⟨j.val + 1, by omega⟩ = Sum.inr (q, j) := by
            rw [pathNode_mid q _ (by dsimp; omega) (by dsimp; omega)]
            exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp)))
          refine ⟨(pathCanonLabel (L := L) (d := d) q ⟨j.val + 1, by omega⟩ i).2,
            (pathCanonLabel (L := L) (d := d) q ⟨j.val + 1, by omega⟩ i).1, ?_⟩
          have htp := hto_part q ⟨j.val + 1, by omega⟩ i
          rw [hnode] at htp
          exact htp
      constructor
      · intro hxy
        obtain ⟨ax, jx, hrx⟩ := hto_any x
        obtain ⟨ay, jy, hry⟩ := hto_any y
        have hpx : π x = enc (jx, ax) := hrel_eq _ _ hrx
        have hpy : π y = enc (jy, ay) := hrel_eq _ _ hry
        have heq := enc.injective (hpx.symm.trans (hxy.trans hpy))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Relation.EqvGen.trans _ _ _ hrx (Relation.EqvGen.symm _ _ hry)
      · exact hrel_eq x y
    · intro u
      obtain ⟨⟨j, a⟩, rfl⟩ := enc.surjective u
      exact ⟨(Sum.inl a, j), rfl⟩
    · intro w i j hij
      rcases w with a | ⟨q, m⟩
      · exact (Prod.mk.inj (enc.injective hij)).1
      · have hmlt := m.isLt
        change enc (pathCanonLabel (d := d) q ⟨m.val + 1, by omega⟩ i) =
          enc (pathCanonLabel (d := d) q ⟨m.val + 1, by omega⟩ j) at hij
        exact pathCanonLabel_inj (d := d) hL1 q ⟨m.val + 1, by omega⟩ (enc.injective hij)
    · intro x y hxy
      refine ⟨hxy, ?_⟩
      obtain ⟨⟨u, a⟩, rfl⟩ := enc.surjective x
      obtain ⟨⟨v, b⟩, rfl⟩ := enc.surjective y
      rcases lt_trichotomy a b with hab | rfl | hba
      · let q : BipQ r k := (⟨(a, b), hab⟩, u, v)
        refine ⟨Sum.inr (q, ⟨0, by omega⟩), ⟨0, hrpos⟩, ⟨r - d, by omega⟩, ?_, ?_⟩
        · change enc (pathCanonLabel (d := d) q ⟨1, by omega⟩ ⟨0, hrpos⟩) = enc (u, a)
          rw [pathCanonLabel_mid q _ (by dsimp; omega) (by dsimp; omega)]
          have h0lt : (0 : ℕ) < r - d := by omega
          simp [h0lt, q, finShift, Nat.mod_eq_of_lt u.isLt]
        · change enc (pathCanonLabel (d := d) q ⟨1, by omega⟩ ⟨r - d, by omega⟩) = enc (v, b)
          rw [pathCanonLabel_mid q _ (by dsimp; omega) (by dsimp; omega)]
          simp [q, finShift, Nat.mod_eq_of_lt v.isLt]
      · exact ⟨Sum.inl a, u, v, rfl, rfl⟩
      · let q : BipQ r k := (⟨(b, a), hba⟩, v, u)
        refine ⟨Sum.inr (q, ⟨0, by omega⟩), ⟨r - d, by omega⟩, ⟨0, hrpos⟩, ?_, ?_⟩
        · change enc (pathCanonLabel (d := d) q ⟨1, by omega⟩ ⟨r - d, by omega⟩) = enc (u, a)
          rw [pathCanonLabel_mid q _ (by dsimp; omega) (by dsimp; omega)]
          simp [q, finShift, Nat.mod_eq_of_lt u.isLt]
        · change enc (pathCanonLabel (d := d) q ⟨1, by omega⟩ ⟨0, hrpos⟩) = enc (v, b)
          rw [pathCanonLabel_mid q _ (by dsimp; omega) (by dsimp; omega)]
          have h0lt : (0 : ℕ) < r - d := by omega
          simp [h0lt, q, finShift, Nat.mod_eq_of_lt v.isLt]
  exact ⟨hval, hreal⟩

/-- Main Theorem 2 (`path_beta_nonzero`):
For every `r ≥ 3`, `k ≥ 2`, and nonempty `S ⊆ {1, ..., r - 1}` whose minimum element `s = r - d`
satisfies `L * d = r` with `L ≥ 2, d ≥ 1` (in particular EVERY `S = {r - 1}`, including the
triangle graph `r = 3, S = {2}` — with ZERO sign condition!):
1. `G^path_{r,k,L}` has a rooted tree decomposition of width at most `k`;
2. A canonical valid realizing assignment `g*` of `K_{r*(k+1)}` exists;
3. EVERY valid realizing assignment `g` of `K_{r*(k+1)}` has weight `AssignWeight = +1`;
4. Consequently `β_{r,S}(G^path_{r,k,L}, K_{r*(k+1)}) ≥ 1 > 0`! -/
theorem path_beta_nonzero {r k L d : ℕ} {S : Finset ℕ}
    (hk : 2 ≤ k) (hL : 2 ≤ L) (hd : 1 ≤ d) (hLd : L * d = r)
    (hmin_mem : r - d ∈ S) (hmin : ∀ x ∈ S, r - d ≤ x) :
    ∃ (D : RootedTreeDecomp (pathAdj r k L) (Unit ⊕ (BipQ r k × Fin (L - 1)))),
      (∀ t, (D.bag t).card ≤ k + 1) ∧
      ∃ gstar : pathEdges r k L → Matching r,
        ValidAssignment S (pathEdges r k L) gstar ∧
        RealizesKn (pathEdges r k L) gstar (r * (k + 1)) ∧
        (∀ g : pathEdges r k L → Matching r,
          ValidAssignment S (pathEdges r k L) g →
          RealizesKn (pathEdges r k L) g (r * (k + 1)) →
          AssignWeight S (pathEdges r k L) g = 1) ∧
        ∀ (F : Finset (pathEdges r k L → Matching r)),
          gstar ∈ F →
          (∀ g ∈ F, ValidAssignment S (pathEdges r k L) g ∧
            RealizesKn (pathEdges r k L) g (r * (k + 1))) →
          1 ≤ ∑ g ∈ F, AssignWeight S (pathEdges r k L) g := by
  obtain ⟨hval, hreal⟩ := path_canonical_realizes (k := k) hL hd hLd hmin_mem hmin
  have hall_one : ∀ g : pathEdges r k L → Matching r,
      ValidAssignment S (pathEdges r k L) g →
      RealizesKn (pathEdges r k L) g (r * (k + 1)) →
      AssignWeight S (pathEdges r k L) g = 1 := by
    intro g hgval hgreal
    have hminM : ∀ e : pathEdges r k L, r - d ≤ (g e).size := by
      intro e
      by_contra hlt
      push Not at hlt
      have hzero := alpha_lt_min_eq_zero hmin hlt
      exact hgval e hzero
    unfold AssignWeight
    refine Finset.prod_eq_one fun e _ => ?_
    rw [path_all_edges_exact_s hk hL hd hLd hminM hgreal e, alpha_min_eq_one hmin_mem hmin]
  refine ⟨pathTreeDecomp r k L hL, pathTreeDecomp_width r k L hk hL,
    pathCanonAssign (d := d) (by omega), hval, hreal, hall_one, ?_⟩
  intro F hmem hF
  have hsum : ∑ g ∈ F, AssignWeight S (pathEdges r k L) g = (F.card : ℤ) := by
    calc ∑ g ∈ F, AssignWeight S (pathEdges r k L) g
        = ∑ _g ∈ F, (1 : ℤ) := Finset.sum_congr rfl fun g hg => hall_one g (hF g hg).1 (hF g hg).2
      _ = (F.card : ℤ) := by simp
  rw [hsum]
  have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨_, hmem⟩
  exact_mod_cast hpos

/-- Corollary 2 (`r_line_graph_witness`):
For EVERY `r ≥ 3` and EVERY `k ≥ 2`, the `r`-line graph `S = {r - 1}` (including the triangle
graph `r = 3, S = {2}`) achieves `β_{r,{r-1}}(G^path_{r,k,r}, K_{r*(k+1)}) ≥ 1 > 0` with
`tw(G^path_{r,k,r}) ≤ k` for all `r ≥ 3, k ≥ 2`. -/
theorem r_line_graph_witness {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    ∃ (D : RootedTreeDecomp (pathAdj r k r) (Unit ⊕ (BipQ r k × Fin (r - 1)))),
      (∀ t, (D.bag t).card ≤ k + 1) ∧
      ∃ gstar : pathEdges r k r → Matching r,
        ValidAssignment {r - 1} (pathEdges r k r) gstar ∧
        RealizesKn (pathEdges r k r) gstar (r * (k + 1)) ∧
        (∀ g : pathEdges r k r → Matching r,
          ValidAssignment {r - 1} (pathEdges r k r) g →
          RealizesKn (pathEdges r k r) g (r * (k + 1)) →
          AssignWeight {r - 1} (pathEdges r k r) g = 1) ∧
        ∀ (F : Finset (pathEdges r k r → Matching r)),
          gstar ∈ F →
          (∀ g ∈ F, ValidAssignment {r - 1} (pathEdges r k r) g ∧
            RealizesKn (pathEdges r k r) g (r * (k + 1))) →
          1 ≤ ∑ g ∈ F, AssignWeight {r - 1} (pathEdges r k r) g :=
  path_beta_nonzero (r := r) (k := k) (L := r) (d := 1) (S := {r - 1})
    hk (by omega) le_rfl (mul_one r) (by simp) (by intro x hx; simp at hx; omega)

/-- Corollary 3 (`triangle_graph_witness`):
Exact instantiation for the triangle graph `r = 3, S = {2}` and ANY `k ≥ 2`. -/
theorem triangle_graph_witness (k : ℕ) (hk : 2 ≤ k) :
    ∃ (D : RootedTreeDecomp (pathAdj 3 k 3) (Unit ⊕ (BipQ 3 k × Fin 2))),
      (∀ t, (D.bag t).card ≤ k + 1) ∧
      ∃ gstar : pathEdges 3 k 3 → Matching 3,
        ValidAssignment {2} (pathEdges 3 k 3) gstar ∧
        RealizesKn (pathEdges 3 k 3) gstar (3 * (k + 1)) ∧
        (∀ g : pathEdges 3 k 3 → Matching 3,
          ValidAssignment {2} (pathEdges 3 k 3) g →
          RealizesKn (pathEdges 3 k 3) g (3 * (k + 1)) →
          AssignWeight {2} (pathEdges 3 k 3) g = 1) ∧
        ∀ (F : Finset (pathEdges 3 k 3 → Matching 3)),
          gstar ∈ F →
          (∀ g ∈ F, ValidAssignment {2} (pathEdges 3 k 3) g ∧
            RealizesKn (pathEdges 3 k 3) g (3 * (k + 1))) →
          1 ≤ ∑ g ∈ F, AssignWeight {2} (pathEdges 3 k 3) g :=
  r_line_graph_witness (r := 3) (k := k) (by decide) hk

end WLCert
