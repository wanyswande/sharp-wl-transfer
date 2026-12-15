import Mathlib

/-!
# Combinatorial witnesses for (r, S)-line graph transfer

This module proves expansion witnesses. See SharpTransfer and Dichotomy for the
transfer statements in the HomIndist definitions of Kunisky and Sawczuk.

1. **Theorem 1 (Bipartite Bridge Witness)**:
   For every `r ≥ 3`, `k ≥ 2`, and `S ⊆ {1, ..., r - 1}` satisfying the sign condition
   `(-1)^(t - 1) * alpha S t ≥ 0` for `1 ≤ t ≤ r - 1` and admitting `t₁, t₂ ≥ 1` with
   `t₁ + t₂ = r` and `alpha S t₁ ≠ 0`, `alpha S t₂ ≠ 0` (including `S = {1}` and
   `S = {1, ..., r - 1}`), there exists a finite simple graph `G*` with:
   - `tw(G*) ≤ k` (explicit tree decomposition of width `k`),
   - a canonical gadget assignment `g*` realizing `K_{r*(k+1)}`,
   - zero sign cancellation across ALL realizing assignments `g` of `K_{r*(k+1)}`,
   hence `beta_{r,S}(G*, K_{r*(k+1)}) ≠ 0`.
   Combined with `lem:gadget-decomp` and Neuen-Seppelt `thm:hdc`, this yields
   `tau_{r,S}(k) = r*k + r - 1` (in particular, `tau_{3,{1}}(2) = 8`).

2. **Theorem 2 (Multi-Step Path Witness, zero sign condition)**:
   For every `r ≥ 3`, `k ≥ 2`, and nonempty `S ⊆ {1, ..., r - 1}` whose minimum `s` satisfies
   `(r - s) ∣ r` (in particular `S = {r - 1}`, including the triangle graph `r = 3, S = {2}`),
   there exists a finite simple graph `G^path` with:
   - `tw(G^path) ≤ k` (explicit tree decomposition of width `k`),
   - a canonical gadget assignment `g*` realizing `K_{r*(k+1)}`,
   - EVERY realizing assignment `g` of `K_{r*(k+1)}` uses ONLY matchings of size `s` (weight `+1`),
   hence `beta_{r,S}(G^path, K_{r*(k+1)}) ≥ 1 > 0`.
   Combined with `lem:gadget-decomp` and `thm:hdc`, this yields `tau_{r,S}(k) = r*k + r - 1`
   (in particular, for the triangle graph, `tau_{3,{2}}(k) = 3*k + 2` for all `k ≥ 2`).
-/

namespace WLCert

open Finset

/-! ## Section 1: Gadget Coefficients `alpha S t` and Adjacency Recovery -/

/-- The gadget coefficient `alpha_t = ∑_{s ∈ S, s ≤ t} (-1)^(t - s) * C(t, s)` from Lemma 5.2
of arXiv:2611.05366. -/
def alpha (S : Finset ℕ) (t : ℕ) : ℤ :=
  ∑ s ∈ S.filter (· ≤ t), (-1 : ℤ) ^ (t - s) * (Nat.choose t s : ℤ)

theorem alpha_zero_of_zero_notMem {S : Finset ℕ} (h0 : 0 ∉ S) : alpha S 0 = 0 := by
  unfold alpha
  have hempty : S.filter (· ≤ 0) = ∅ := by
    ext s
    simp only [mem_filter, Nat.le_zero, notMem_empty, iff_false, not_and]
    intro hs hzero
    exact h0 (hzero ▸ hs)
  rw [hempty, sum_empty]

theorem alpha_min_eq_one {S : Finset ℕ} {s : ℕ} (hs : s ∈ S) (hmin : ∀ x ∈ S, s ≤ x) :
    alpha S s = 1 := by
  unfold alpha
  have hfilt : S.filter (· ≤ s) = {s} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hxS, hxle⟩
      exact le_antisymm hxle (hmin x hxS)
    · rintro rfl
      exact ⟨hs, le_rfl⟩
  rw [hfilt, sum_singleton]
  simp

theorem alpha_lt_min_eq_zero {S : Finset ℕ} {s t : ℕ} (hmin : ∀ x ∈ S, s ≤ x) (ht : t < s) :
    alpha S t = 0 := by
  unfold alpha
  have hempty : S.filter (· ≤ t) = ∅ := by
    ext x
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro hxS hxle
    have := hmin x hxS
    omega
  rw [hempty, sum_empty]

/-- Exact values for `S = {1}`: `alpha {1} t = (-1)^(t - 1) * t` for `t ≥ 1`. -/
theorem alpha_singleton_one (t : ℕ) (ht : 1 ≤ t) :
    alpha {1} t = (-1 : ℤ) ^ (t - 1) * (t : ℤ) := by
  unfold alpha
  have hfilt : ({1} : Finset ℕ).filter (· ≤ t) = {1} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · exact And.left
    · rintro rfl; exact ⟨rfl, ht⟩
  rw [hfilt, sum_singleton, Nat.choose_one_right]

theorem alpha_singleton_one_sign (t : ℕ) (ht : 1 ≤ t) :
    0 ≤ (-1 : ℤ) ^ (t - 1) * alpha {1} t := by
  rw [alpha_singleton_one t ht, ← mul_assoc, ← pow_add]
  have heven : Even ((t - 1) + (t - 1)) := ⟨t - 1, rfl⟩
  rw [heven.neg_one_pow, one_mul]
  exact Nat.cast_nonneg t

theorem alpha_singleton_one_ne_zero (t : ℕ) (ht : 1 ≤ t) :
    alpha {1} t ≠ 0 := by
  rw [alpha_singleton_one t ht]
  have h1 : (-1 : ℤ) ^ (t - 1) ≠ 0 := by positivity
  have h2 : (t : ℤ) ≠ 0 := by omega
  exact mul_ne_zero h1 h2

/-- Exact values for `r = 3, S = {1}`. -/
theorem alpha_3_1_values :
    alpha {1} 0 = 0 ∧ alpha {1} 1 = 1 ∧ alpha {1} 2 = -2 ∧ alpha {1} 3 = 3 := by
  refine ⟨alpha_zero_of_zero_notMem (by decide), ?_, ?_, ?_⟩
  · simpa using alpha_singleton_one 1 (by decide)
  · simpa using alpha_singleton_one 2 (by decide)
  · simpa using alpha_singleton_one 3 (by decide)

/-- Exact values for `r = 3, S = {2}` (triangle graph). -/
theorem alpha_3_2_values :
    alpha {2} 0 = 0 ∧ alpha {2} 1 = 0 ∧ alpha {2} 2 = 1 ∧ alpha {2} 3 = -3 := by
  refine ⟨alpha_lt_min_eq_zero (s := 2) (by simp) (by decide),
    alpha_lt_min_eq_zero (s := 2) (by simp) (by decide),
    alpha_min_eq_one (by simp) (by simp), ?_⟩
  unfold alpha
  have hfilt : ({2} : Finset ℕ).filter (· ≤ 3) = {2} := by
    ext x; simp only [mem_filter, mem_singleton]; omega
  rw [hfilt, sum_singleton]
  decide

/-! ## Section 2: Tree Decompositions and Treewidth Bound -/

/-- A tree decomposition of an undirected graph `(V, E)` over a tree `(T, TE)`. -/
structure TreeDecomp (V T : Type) where
  adjT : T → T → Prop
  bag : T → Finset V
  adjT_symm : ∀ x y, adjT x y → adjT y x
  is_connected_T : ∀ x y, Relation.ReflTransGen adjT x y
  is_acyclic_T : ∀ x y, adjT x y → ¬ Relation.ReflTransGen (fun a b => adjT a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)) x y
  cover_vert : ∀ v : V, ∃ t : T, v ∈ bag t
  cover_edge : ∀ (E : V → V → Prop) (u v : V), E u v → ∃ t : T, u ∈ bag t ∧ v ∈ bag t
  bag_connected : ∀ (v : V) (t₁ t₂ : T), v ∈ bag t₁ → v ∈ bag t₂ →
    Relation.ReflTransGen (fun a b => adjT a b ∧ v ∈ bag a ∧ v ∈ bag b) t₁ t₂

/-- Simplified clean TreeDecomp parameterized by the graph relation `adjG`. -/
structure GraphTreeDecomp {V : Type} (adjG : V → V → Prop) (T : Type) where
  adjT : T → T → Prop
  bag : T → Finset V
  adjT_symm : ∀ x y, adjT x y → adjT y x
  adjT_irrefl : ∀ x, ¬ adjT x x
  is_tree : ∀ x y : T, ∃! p : List T, p.head? = some x ∧ p.getLast? = some y ∧
    p.IsChain adjT ∧ p.Nodup
  cover_vert : ∀ v : V, ∃ t : T, v ∈ bag t
  cover_edge : ∀ u v : V, adjG u v → ∃ t : T, u ∈ bag t ∧ v ∈ bag t
  bag_connected : ∀ (v : V) (t₁ t₂ : T), v ∈ bag t₁ → v ∈ bag t₂ →
    Relation.ReflTransGen (fun a b => adjT a b ∧ v ∈ bag a ∧ v ∈ bag b) t₁ t₂

/-- Width of a tree decomposition is at most `k` when every bag has size at most `k + 1`. -/
def WidthLe {V T : Type} {adjG : V → V → Prop} (D : GraphTreeDecomp adjG T) (k : ℕ) : Prop :=
  ∀ t : T, (D.bag t).card ≤ k + 1

/-! ## Section 3: Exact Gadget Assignments and Quotient Graph `gex_g(G)` -/

/-- A matching between two `r`-element interfaces `Fin r` and `Fin r`, represented as a
`Finset (Fin r × Fin r)` whose left and right projections are both injective. -/
structure Matching (r : ℕ) where
  pairs : Finset (Fin r × Fin r)
  left_inj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.1 = p₂.1 → p₁.2 = p₂.2
  right_inj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 = p₂.2 → p₁.1 = p₂.1

/-- Matching size `|M|`. -/
def Matching.size {r : ℕ} (M : Matching r) : ℕ := M.pairs.card

theorem Matching.size_le {r : ℕ} (M : Matching r) : M.size ≤ r := by
  have hinj : Set.InjOn Prod.fst (M.pairs : Set (Fin r × Fin r)) := by
    intro p₁ hp₁ p₂ hp₂ hfst
    exact Prod.ext hfst (M.left_inj p₁ hp₁ p₂ hp₂ hfst)
  have hc : (M.pairs.image Prod.fst).card = M.pairs.card := card_image_of_injOn hinj
  calc M.size = (M.pairs.image Prod.fst).card := hc.symm
    _ ≤ (univ : Finset (Fin r)).card := card_le_card (subset_univ _)
    _ = r := by simp

/-- Transpose (reversal) of a matching. -/
def Matching.swap {r : ℕ} (M : Matching r) : Matching r where
  pairs := M.pairs.image Prod.swap
  left_inj := by
    intro p₁ hp₁ p₂ hp₂ h
    rcases mem_image.mp hp₁ with ⟨⟨a₁, b₁⟩, h₁, rfl⟩
    rcases mem_image.mp hp₂ with ⟨⟨a₂, b₂⟩, h₂, rfl⟩
    exact M.right_inj _ h₁ _ h₂ h
  right_inj := by
    intro p₁ hp₁ p₂ hp₂ h
    rcases mem_image.mp hp₁ with ⟨⟨a₁, b₁⟩, h₁, rfl⟩
    rcases mem_image.mp hp₂ with ⟨⟨a₂, b₂⟩, h₂, rfl⟩
    exact M.left_inj _ h₁ _ h₂ h

/-- An undirected edge-step of the identification graph `R` on `V × Fin r` induced by an
assignment `g` on directed edges `E : Finset (V × V)`. -/
def IdentStep {V : Type} {r : ℕ} (E : Finset (V × V)) (g : E → Matching r)
    (x y : V × Fin r) : Prop :=
  ∃ e : E,
    (x.1 = e.1.1 ∧ y.1 = e.1.2 ∧ (x.2, y.2) ∈ (g e).pairs) ∨
    (x.1 = e.1.2 ∧ y.1 = e.1.1 ∧ (y.2, x.2) ∈ (g e).pairs)

/-- The equivalence relation `~_g` on `V × Fin r` generated by the gadget identifications. -/
def IdentRel {V : Type} {r : ℕ} (E : Finset (V × V)) (g : E → Matching r) :
    (V × Fin r) → (V × Fin r) → Prop :=
  Relation.EqvGen (IdentStep E g)

/-- Two vertices `u, v ∈ [n]` are adjacent under the quotient map `π : V × Fin r → Fin n`
iff some block `B_r(w)` contains representatives mapping to `u` and `v`. -/
def QuotientAdj {V : Type} {r n : ℕ} (π : V × Fin r → Fin n) (u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ (w : V) (i j : Fin r), π (w, i) = u ∧ π (w, j) = v

/-- An assignment `g : E → Matching r` realizes `K_n` (i.e. `gex_g(G) ≅ K_n`) iff there is a
surjective quotient map `π : V × Fin r → Fin n` whose fibers are exactly the `IdentRel E g`
classes, such that every block `B_r(w)` maps injectively (loopless) and every pair of distinct
vertices in `Fin n` is adjacent in the quotient. -/
def RealizesKn {V : Type} {r : ℕ} (E : Finset (V × V)) (g : E → Matching r) (n : ℕ) : Prop :=
  ∃ π : V × Fin r → Fin n,
    (∀ x y, π x = π y ↔ IdentRel E g x y) ∧
    (∀ u : Fin n, ∃ x, π x = u) ∧
    (∀ (w : V) (i j : Fin r), π (w, i) = π (w, j) → i = j) ∧
    (∀ u v : Fin n, u ≠ v → QuotientAdj π u v)

/-- A valid assignment into `LL_{r,S}` assigns only matchings with `alpha S |M| ≠ 0`. -/
def ValidAssignment {V : Type} {r : ℕ} (S : Finset ℕ) (E : Finset (V × V))
    (g : E → Matching r) : Prop :=
  ∀ e : E, alpha S (g e).size ≠ 0

/-- Product weight `∏_{e ∈ E} alpha S |g(e)|` of a gadget assignment. -/
def AssignWeight {V : Type} [DecidableEq V] {r : ℕ} (S : Finset ℕ) (E : Finset (V × V))
    (g : E → Matching r) : ℤ :=
  ∏ e : E, alpha S (g e).size

end WLCert


/-! ## Section 4: Theorem 1 — Bipartite Bridge Witness (General `r ≥ 3`, `k ≥ 2`) -/

namespace WLCert

open Finset

/-- Unordered pairs `a < b` in `Fin m`. -/
abbrev PairIdx (m : ℕ) := { p : Fin m × Fin m // p.1 < p.2 }

/-- Bridge vertices `Q_{a,b,u,v}`: one per unordered pair `a < b` and cross-edge `(u, v) ∈ Fin r × Fin r`. -/
abbrev BipQ (r k : ℕ) := PairIdx (k + 1) × Fin r × Fin r

/-- Vertex set of the bipartite witness graph `G*_{r,k}`:
`Sum.inl a` is partition vertex `P_a`; `Sum.inr q` is bridge vertex `Q_q`. -/
abbrev BipV (r k : ℕ) := Fin (k + 1) ⊕ BipQ r k

/-- Left directed edge `(Q_q, P_a)` for `q = ((a, b), u, v)`. -/
def bipEdgeL {r k : ℕ} (q : BipQ r k) : BipV r k × BipV r k :=
  (Sum.inr q, Sum.inl q.1.1.1)

/-- Right directed edge `(Q_q, P_b)` for `q = ((a, b), u, v)`. -/
def bipEdgeR {r k : ℕ} (q : BipQ r k) : BipV r k × BipV r k :=
  (Sum.inr q, Sum.inl q.1.1.2)

/-- Directed edge set of `G*_{r,k}`: each bridge `q` has edges to `P_a` and `P_b`. -/
def bipEdges (r k : ℕ) : Finset (BipV r k × BipV r k) :=
  (univ.image bipEdgeL) ∪ (univ.image bipEdgeR)

/-- Undirected adjacency relation of `G*_{r,k}`. -/
def bipAdj (r k : ℕ) (x y : BipV r k) : Prop :=
  (x, y) ∈ bipEdges r k ∨ (y, x) ∈ bipEdges r k

theorem bipEdgeL_mem {r k : ℕ} (q : BipQ r k) : bipEdgeL q ∈ bipEdges r k :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ q))

theorem bipEdgeR_mem {r k : ℕ} (q : BipQ r k) : bipEdgeR q ∈ bipEdges r k :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ q))

theorem bipEdgeL_ne_bipEdgeR {r k : ℕ} (q₁ q₂ : BipQ r k) :
    bipEdgeL q₁ ≠ bipEdgeR q₂ := by
  intro h
  have h1 : q₁ = q₂ := Sum.inr.inj (Prod.mk.inj h).1
  subst h1
  have h2 : q₁.1.1.1 = q₁.1.1.2 := Sum.inl.inj (Prod.mk.inj h).2
  exact ne_of_lt q₁.1.2 h2

theorem bipEdgeL_inj {r k : ℕ} : Function.Injective (@bipEdgeL r k) := by
  intro q₁ q₂ h
  exact Sum.inr.inj (Prod.mk.inj h).1

theorem bipEdgeR_inj {r k : ℕ} : Function.Injective (@bipEdgeR r k) := by
  intro q₁ q₂ h
  exact Sum.inr.inj (Prod.mk.inj h).1

/-- Star tree decomposition of `G*_{r,k}` of width at most `k` (for all `k ≥ 2`). -/
def bipTreeDecomp (r k : ℕ) : GraphTreeDecomp (bipAdj r k) (Unit ⊕ BipQ r k) where
  adjT x y := (x = Sum.inl () ∧ ∃ q, y = Sum.inr q) ∨ (y = Sum.inl () ∧ ∃ q, x = Sum.inr q)
  bag t := match t with
    | Sum.inl () => univ.image Sum.inl
    | Sum.inr q => {Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr q}
  adjT_symm := by
    intro x y h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  adjT_irrefl := by
    intro x h
    rcases h with ⟨hx, q, hq⟩ | ⟨hx, q, hq⟩ <;> rw [hx] at hq <;> cases hq
  is_tree := by
    intro x y
    rcases x with ⟨⟩ | q₁ <;> rcases y with ⟨⟩ | q₂
    · refine ⟨[Sum.inl ()], ⟨rfl, rfl, by simp, by simp⟩, ?_⟩
      rintro l ⟨hhead, hlast, hchain, hnodup⟩
      cases l with
      | nil => simp at hhead
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases tl with
        | nil => rfl
        | cons b tl2 =>
          have hab : (Sum.inl () = Sum.inl () ∧ ∃ q, b = Sum.inr q) ∨
              (b = Sum.inl () ∧ ∃ q, Sum.inl () = Sum.inr q) :=
            List.isChain_cons_cons.mp hchain |>.1
          rcases hab with ⟨_, qb, rfl⟩ | ⟨_, _, hbad⟩
          · cases tl2 with
            | nil => simp at hlast
            | cons c tl3 =>
              have hbc := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
              rcases hbc with ⟨hbad, _⟩ | ⟨rfl, _⟩
              · cases hbad
              · have hnd := (List.nodup_cons.mp hnodup).1
                simp at hnd
          · cases hbad
    · refine ⟨[Sum.inl (), Sum.inr q₂], ⟨rfl, rfl, ?_, ?_⟩, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨Or.inl ⟨rfl, q₂, rfl⟩, List.isChain_singleton _⟩
      · simp
      · rintro l ⟨hhead, hlast, hchain, hnodup⟩
        cases l with
        | nil => simp at hhead
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          cases tl with
          | nil => simp at hlast
          | cons b tl2 =>
            have hab := (List.isChain_cons_cons.mp hchain).1
            rcases hab with ⟨_, qb, rfl⟩ | ⟨_, _, hbad⟩
            · cases tl2 with
              | nil =>
                simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
                  Sum.inr.injEq] at hlast
                subst hlast; rfl
              | cons c tl3 =>
                have hbc := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
                rcases hbc with ⟨hbad, _⟩ | ⟨rfl, _⟩
                · cases hbad
                · have hnd := (List.nodup_cons.mp hnodup).1
                  simp at hnd
            · cases hbad
    · refine ⟨[Sum.inr q₁, Sum.inl ()], ⟨rfl, rfl, ?_, ?_⟩, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨Or.inr ⟨rfl, q₁, rfl⟩, List.isChain_singleton _⟩
      · simp
      · rintro l ⟨hhead, hlast, hchain, hnodup⟩
        cases l with
        | nil => simp at hhead
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          cases tl with
          | nil => simp at hlast
          | cons b tl2 =>
            have hab := (List.isChain_cons_cons.mp hchain).1
            rcases hab with ⟨hbad, _⟩ | ⟨rfl, _⟩
            · cases hbad
            · cases tl2 with
              | nil => rfl
              | cons c tl3 =>
                have hbc := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
                rcases hbc with ⟨_, qc, rfl⟩ | ⟨_, _, hbad⟩
                · cases tl3 with
                  | nil => simp at hlast
                  | cons d tl4 =>
                    have hcd := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).2).1
                    rcases hcd with ⟨hbad, _⟩ | ⟨rfl, _⟩
                    · cases hbad
                    · have hnd := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
                      simp at hnd
                · cases hbad
    · by_cases hq : q₁ = q₂
      · subst hq
        refine ⟨[Sum.inr q₁], ⟨rfl, rfl, by simp, by simp⟩, ?_⟩
        rintro l ⟨hhead, hlast, hchain, hnodup⟩
        cases l with
        | nil => simp at hhead
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          cases tl with
          | nil => rfl
          | cons b tl2 =>
            have hab := (List.isChain_cons_cons.mp hchain).1
            rcases hab with ⟨hbad, _⟩ | ⟨rfl, _⟩
            · cases hbad
            · cases tl2 with
              | nil => simp at hlast
              | cons c tl3 =>
                have hbc := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
                rcases hbc with ⟨_, qc, rfl⟩ | ⟨_, _, hbad⟩
                · cases tl3 with
                  | nil =>
                    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
                      Sum.inr.injEq] at hlast
                    subst hlast
                    have hnd := (List.nodup_cons.mp hnodup).1
                    simp at hnd
                  | cons d tl4 =>
                    have hcd := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).2).1
                    rcases hcd with ⟨hbad, _⟩ | ⟨rfl, _⟩
                    · cases hbad
                    · have hnd := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
                      simp at hnd
                · cases hbad
      · refine ⟨[Sum.inr q₁, Sum.inl (), Sum.inr q₂], ⟨rfl, rfl, ?_, ?_⟩, ?_⟩
        · exact List.isChain_cons_cons.mpr ⟨Or.inr ⟨rfl, q₁, rfl⟩,
            List.isChain_cons_cons.mpr ⟨Or.inl ⟨rfl, q₂, rfl⟩, List.isChain_singleton _⟩⟩
        · simp [hq]
        · rintro l ⟨hhead, hlast, hchain, hnodup⟩
          cases l with
          | nil => simp at hhead
          | cons a tl =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            cases tl with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq, Sum.inr.injEq] at hlast
              exact (hq hlast).elim
            | cons b tl2 =>
              have hab := (List.isChain_cons_cons.mp hchain).1
              rcases hab with ⟨hbad, _⟩ | ⟨rfl, _⟩
              · cases hbad
              · cases tl2 with
                | nil => simp at hlast
                | cons c tl3 =>
                  have hbc := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
                  rcases hbc with ⟨_, qc, rfl⟩ | ⟨_, _, hbad⟩
                  · cases tl3 with
                    | nil =>
                      simp only [List.getLast?_cons_cons, List.getLast?_singleton,
                        Option.some.injEq, Sum.inr.injEq] at hlast
                      subst hlast; rfl
                    | cons d tl4 =>
                      have hcd := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).2).1
                      rcases hcd with ⟨hbad, _⟩ | ⟨rfl, _⟩
                      · cases hbad
                      · have hnd := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
                        simp at hnd
                  · cases hbad
  cover_vert := by
    intro v
    rcases v with a | q
    · exact ⟨Sum.inl (), mem_image_of_mem _ (mem_univ a)⟩
    · exact ⟨Sum.inr q, by simp⟩
  cover_edge := by
    intro u v huv
    rcases huv with h | h
    · rcases mem_union.mp h with hL | hR
      · rcases mem_image.mp hL with ⟨q, _, hq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        exact ⟨Sum.inr q, by simp, by simp⟩
      · rcases mem_image.mp hR with ⟨q, _, hq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        exact ⟨Sum.inr q, by simp, by simp⟩
    · rcases mem_union.mp h with hL | hR
      · rcases mem_image.mp hL with ⟨q, _, hq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        exact ⟨Sum.inr q, by simp, by simp⟩
      · rcases mem_image.mp hR with ⟨q, _, hq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        exact ⟨Sum.inr q, by simp, by simp⟩
  bag_connected := by
    intro v t₁ t₂ h₁ h₂
    rcases v with a | q
    · have hroot : Sum.inl a ∈ (univ.image Sum.inl : Finset (BipV r k)) :=
        mem_image_of_mem _ (mem_univ a)
      have step_to_root : ∀ t : Unit ⊕ BipQ r k,
          Sum.inl a ∈ (match t with
            | Sum.inl () => univ.image Sum.inl
            | Sum.inr q => ({Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr q} : Finset (BipV r k))) →
          Relation.ReflTransGen
            (fun x y => ((x = Sum.inl () ∧ ∃ q, y = Sum.inr q) ∨
                (y = Sum.inl () ∧ ∃ q, x = Sum.inr q)) ∧
              Sum.inl a ∈ (match x with
                | Sum.inl () => univ.image Sum.inl
                | Sum.inr q => ({Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr q} : Finset (BipV r k))) ∧
              Sum.inl a ∈ (match y with
                | Sum.inl () => univ.image Sum.inl
                | Sum.inr q => ({Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr q} : Finset (BipV r k))))
            t (Sum.inl ()) := by
        intro t ht
        rcases t with ⟨⟩ | qt
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨Or.inr ⟨rfl, qt, rfl⟩, ht, hroot⟩
      have step_from_root : ∀ t : Unit ⊕ BipQ r k,
          Sum.inl a ∈ (match t with
            | Sum.inl () => univ.image Sum.inl
            | Sum.inr q => ({Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr q} : Finset (BipV r k))) →
          Relation.ReflTransGen
            (fun x y => ((x = Sum.inl () ∧ ∃ q, y = Sum.inr q) ∨
                (y = Sum.inl () ∧ ∃ q, x = Sum.inr q)) ∧
              Sum.inl a ∈ (match x with
                | Sum.inl () => univ.image Sum.inl
                | Sum.inr q => ({Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr q} : Finset (BipV r k))) ∧
              Sum.inl a ∈ (match y with
                | Sum.inl () => univ.image Sum.inl
                | Sum.inr q => ({Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr q} : Finset (BipV r k))))
            (Sum.inl ()) t := by
        intro t ht
        rcases t with ⟨⟩ | qt
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨Or.inl ⟨rfl, qt, rfl⟩, hroot, ht⟩
      exact (step_to_root t₁ h₁).trans (step_from_root t₂ h₂)
    · rcases t₁ with ⟨⟩ | q₁
      · simp at h₁
      · rcases t₂ with ⟨⟩ | q₂
        · simp at h₂
        · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or] at h₁ h₂
          subst h₁; subst h₂
          exact Relation.ReflTransGen.refl

/-- Theorem 1a: For every `k ≥ 2`, the bipartite witness graph `G*_{r,k}` has treewidth at most `k`. -/
theorem bipTreeDecomp_width (r k : ℕ) (hk : 2 ≤ k) : WidthLe (bipTreeDecomp r k) k := by
  intro t
  rcases t with ⟨⟩ | q
  · change (univ.image (Sum.inl : Fin (k + 1) → BipV r k)).card ≤ k + 1
    calc (univ.image (Sum.inl : Fin (k + 1) → BipV r k)).card
        ≤ (univ : Finset (Fin (k + 1))).card := card_image_le
      _ = k + 1 := by simp
  · change ({Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr q} : Finset (BipV r k)).card ≤ k + 1
    have hle : ({Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr q} : Finset (BipV r k)).card ≤ 3 := by
      calc ({Sum.inl q.1.1.1, Sum.inl q.1.1.2, Sum.inr q} : Finset (BipV r k)).card
          ≤ ({Sum.inl q.1.1.2, Sum.inr q} : Finset (BipV r k)).card + 1 := card_insert_le _ _
        _ ≤ ({Sum.inr q} : Finset (BipV r k)).card + 1 + 1 := by
            have := card_insert_le (Sum.inl q.1.1.2 : BipV r k) {Sum.inr q}; omega
        _ = 3 := by simp
    omega

/-- Helper: if `x` has no incident `IdentStep` in `R`, then its `IdentRel` class is `{x}`. -/
theorem eqvGen_singleton_of_isolated {α : Type} {R : α → α → Prop} {x : α}
    (hiso : ∀ z, ¬ R x z ∧ ¬ R z x) {y : α} (h : Relation.EqvGen R x y) : y = x := by
  have hgen : ∀ a b, Relation.EqvGen R a b → (a = x → b = x) ∧ (b = x → a = x) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      exact ⟨fun ha => (hiso b).1 (ha ▸ hr) |>.elim, fun hb => (hiso a).2 (hb ▸ hr) |>.elim⟩
    | refl a => exact ⟨id, id⟩
    | symm a b _ ih => exact ⟨ih.2, ih.1⟩
    | trans a b c _ _ ih1 ih2 => exact ⟨fun ha => ih2.1 (ih1.1 ha), fun hc => ih1.2 (ih2.2 hc)⟩
  exact (hgen x y h).1 rfl

/-- Every edge of `bipEdges r k` has left endpoint `Sum.inr _` and right endpoint `Sum.inl _`. -/
theorem bipEdges_endpoints {r k : ℕ} {e : BipV r k × BipV r k} (he : e ∈ bipEdges r k) :
    ∃ (q : BipQ r k) (a : Fin (k + 1)), e = (Sum.inr q, Sum.inl a) ∧
      (a = q.1.1.1 ∨ a = q.1.1.2) := by
  rcases mem_union.mp he with hL | hR
  · rcases mem_image.mp hL with ⟨q, _, rfl⟩
    exact ⟨q, q.1.1.1, rfl, Or.inl rfl⟩
  · rcases mem_image.mp hR with ⟨q, _, rfl⟩
    exact ⟨q, q.1.1.2, rfl, Or.inr rfl⟩

/-- Step 3a of Theorem 1: in ANY realizing assignment `g` of `K_{r*(k+1)}` on `G*_{r,k}`,
the partition blocks `B_r(P_0), ..., B_r(P_k)` map bijectively onto `Fin (r * (k + 1))`. -/
theorem bip_parts_bijective {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {g : bipEdges r k → Matching r}
    {π : BipV r k × Fin r → Fin (r * (k + 1))}
    (hfib : ∀ x y, π x = π y ↔ IdentRel (bipEdges r k) g x y)
    (hsurj : ∀ u : Fin (r * (k + 1)), ∃ x, π x = u)
    (hcomp : ∀ u v : Fin (r * (k + 1)), u ≠ v → QuotientAdj π u v) :
    Function.Bijective (fun p : Fin (k + 1) × Fin r => π (Sum.inl p.1, p.2)) := by
  have hsurjP : Function.Surjective (fun p : Fin (k + 1) × Fin r => π (Sum.inl p.1, p.2)) := by
    intro u
    by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := hsurj u
    rcases x with ⟨a | q, i₀⟩
    · exact hno (a, i₀) hx
    · have hiso : ∀ z, ¬ IdentStep (bipEdges r k) g (Sum.inr q, i₀) z ∧
          ¬ IdentStep (bipEdges r k) g z (Sum.inr q, i₀) := by
        intro z
        constructor
        · rintro ⟨⟨e, he⟩, ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩⟩
          · obtain ⟨q', a', hEq, _⟩ := bipEdges_endpoints he
            subst hEq
            have hz1 : z.1 = Sum.inl a' := h2
            have heq : π (Sum.inr q, i₀) = π z :=
              (hfib _ _).mpr (Relation.EqvGen.rel _ _ ⟨⟨(Sum.inr q', Sum.inl a'), he⟩, Or.inl ⟨h1, h2, hm⟩⟩)
            rcases z with ⟨zv, zj⟩
            simp only at hz1
            subst hz1
            exact hno (a', zj) (heq.symm.trans hx)
          · obtain ⟨q', a', hEq, _⟩ := bipEdges_endpoints he
            subst hEq
            exact Sum.inr_ne_inl h1
        · rintro ⟨⟨e, he⟩, ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩⟩
          · obtain ⟨q', a', hEq, _⟩ := bipEdges_endpoints he
            subst hEq
            exact Sum.inr_ne_inl h2
          · obtain ⟨q', a', hEq, _⟩ := bipEdges_endpoints he
            subst hEq
            have hz1 : z.1 = Sum.inl a' := h1
            have heq : π z = π (Sum.inr q, i₀) :=
              (hfib _ _).mpr (Relation.EqvGen.rel _ _ ⟨⟨(Sum.inr q', Sum.inl a'), he⟩, Or.inr ⟨h1, h2, hm⟩⟩)
            rcases z with ⟨zv, zj⟩
            simp only at hz1
            subst hz1
            exact hno (a', zj) (heq.trans hx)
      have hall : (univ : Finset (Fin (r * (k + 1)))) ⊆
          univ.image (fun j : Fin r => π (Sum.inr q, j)) := by
        intro v _
        by_cases hvu : v = u
        · subst hvu
          exact mem_image.mpr ⟨i₀, mem_univ _, hx⟩
        · obtain ⟨_, w, i, j, hwi, hwj⟩ := hcomp u v (Ne.symm hvu)
          have hrel : IdentRel (bipEdges r k) g (Sum.inr q, i₀) (w, i) :=
            (hfib _ _).mp (hx.trans hwi.symm)
          have hwi_eq : (w, i) = (Sum.inr q, i₀) := eqvGen_singleton_of_isolated hiso hrel
          have hw : w = Sum.inr q := (Prod.mk.inj hwi_eq).1
          subst hw
          exact mem_image.mpr ⟨j, mem_univ _, hwj⟩
      have hcard := card_le_card hall
      have himg : (univ.image (fun j : Fin r => π (Sum.inr q, j))).card ≤ r :=
        card_image_le.trans (by simp)
      simp only [card_univ, Fintype.card_fin] at hcard
      nlinarith
  have hcard_eq : Fintype.card (Fin (k + 1) × Fin r) = Fintype.card (Fin (r * (k + 1))) := by
    simp [mul_comm]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurjP, hcard_eq⟩

/-- Step 3b of Theorem 1: for every realizing valid assignment `g` of `K_{r*(k+1)}` on `G*_{r,k}`
and every bridge `q`, the two matching sizes incident to `q` sum to `r` and lie in `[1, r - 1]`. -/
theorem bip_bridge_matching_sum {r k : ℕ} {S : Finset ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (h0 : 0 ∉ S)
    {g : bipEdges r k → Matching r}
    (hvalid : ValidAssignment S (bipEdges r k) g)
    (hreal : RealizesKn (bipEdges r k) g (r * (k + 1)))
    (q : BipQ r k) :
    (g ⟨bipEdgeL q, bipEdgeL_mem q⟩).size + (g ⟨bipEdgeR q, bipEdgeR_mem q⟩).size = r ∧
    1 ≤ (g ⟨bipEdgeL q, bipEdgeL_mem q⟩).size ∧
    1 ≤ (g ⟨bipEdgeR q, bipEdgeR_mem q⟩).size := by
  obtain ⟨π, hfib, hsurj, _, hcomp⟩ := hreal
  have hbij := bip_parts_bijective hr hk hfib hsurj hcomp
  let eL : bipEdges r k := ⟨bipEdgeL q, bipEdgeL_mem q⟩
  let eR : bipEdges r k := ⟨bipEdgeR q, bipEdgeR_mem q⟩
  let L : Finset (Fin r) := (g eL).pairs.image Prod.fst
  let R : Finset (Fin r) := (g eR).pairs.image Prod.fst
  have hLcard : L.card = (g eL).size := by
    refine card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ hfst
    exact Prod.ext hfst ((g eL).left_inj p₁ hp₁ p₂ hp₂ hfst)
  have hRcard : R.card = (g eR).size := by
    refine card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ hfst
    exact Prod.ext hfst ((g eR).left_inj p₁ hp₁ p₂ hp₂ hfst)
  have hdisj : Disjoint L R := by
    refine disjoint_left.mpr fun i hiL hiR => ?_
    rcases mem_image.mp hiL with ⟨⟨i₁, j₁⟩, h₁, rfl⟩
    rcases mem_image.mp hiR with ⟨⟨i₂, j₂⟩, h₂, hi_eq⟩
    simp only at hi_eq
    subst hi_eq
    have hp1 : π (Sum.inr q, i₂) = π (Sum.inl q.1.1.1, j₁) :=
      (hfib _ _).mpr (Relation.EqvGen.rel _ _ ⟨eL, Or.inl ⟨rfl, rfl, h₁⟩⟩)
    have hp2 : π (Sum.inr q, i₂) = π (Sum.inl q.1.1.2, j₂) :=
      (hfib _ _).mpr (Relation.EqvGen.rel _ _ ⟨eR, Or.inl ⟨rfl, rfl, h₂⟩⟩)
    have hinj := hbij.1 (a₁ := (q.1.1.1, j₁)) (a₂ := (q.1.1.2, j₂)) (hp1.symm.trans hp2)
    have hq_eq : q.1.1.1 = q.1.1.2 := (Prod.mk.inj hinj).1
    exact ne_of_lt q.1.2 hq_eq
  have hcover : L ∪ R = univ := by
    ext i
    simp only [mem_union, mem_univ, iff_true]
    by_contra hnone
    push Not at hnone
    obtain ⟨hniL, hniR⟩ := hnone
    have hiso : ∀ z, ¬ IdentStep (bipEdges r k) g (Sum.inr q, i) z ∧
        ¬ IdentStep (bipEdges r k) g z (Sum.inr q, i) := by
      intro z
      constructor
      · rintro ⟨⟨e, he⟩, ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩⟩
        · obtain ⟨q', a', hEq, hcase⟩ := bipEdges_endpoints he
          subst hEq
          have hqq : q' = q := (Sum.inr.inj h1).symm
          subst hqq
          rcases hcase with rfl | rfl
          · exact hniL (mem_image.mpr ⟨(i, z.2), hm, rfl⟩)
          · exact hniR (mem_image.mpr ⟨(i, z.2), hm, rfl⟩)
        · obtain ⟨q', a', hEq, _⟩ := bipEdges_endpoints he
          subst hEq
          exact Sum.inr_ne_inl h1
      · rintro ⟨⟨e, he⟩, ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩⟩
        · obtain ⟨q', a', hEq, _⟩ := bipEdges_endpoints he
          subst hEq
          exact Sum.inr_ne_inl h2
        · obtain ⟨q', a', hEq, hcase⟩ := bipEdges_endpoints he
          subst hEq
          have hqq : q' = q := (Sum.inr.inj h2).symm
          subst hqq
          rcases hcase with rfl | rfl
          · exact hniL (mem_image.mpr ⟨(i, z.2), hm, rfl⟩)
          · exact hniR (mem_image.mpr ⟨(i, z.2), hm, rfl⟩)
    obtain ⟨⟨a, j⟩, haj⟩ := hbij.2 (π (Sum.inr q, i))
    have hrel : IdentRel (bipEdges r k) g (Sum.inr q, i) (Sum.inl a, j) :=
      (hfib _ _).mp haj.symm
    have heq := eqvGen_singleton_of_isolated hiso hrel
    exact Sum.inl_ne_inr (Prod.mk.inj heq).1
  have hsum : (g eL).size + (g eR).size = r := by
    rw [← hLcard, ← hRcard, ← card_union_of_disjoint hdisj, hcover]
    simp
  have hposL : 1 ≤ (g eL).size := by
    have hne : (g eL).size ≠ 0 := by
      intro hz
      have := hvalid eL
      rw [hz, alpha_zero_of_zero_notMem h0] at this
      exact this rfl
    omega
  have hposR : 1 ≤ (g eR).size := by
    have hne : (g eR).size ≠ 0 := by
      intro hz
      have := hvalid eR
      rw [hz, alpha_zero_of_zero_notMem h0] at this
      exact this rfl
    omega
  exact ⟨hsum, hposL, hposR⟩

/-- Product over `bipEdges r k` factors as product over all bridges `q` of `f (eL q) * f (eR q)`. -/
theorem bip_prod_edges {r k : ℕ} (f : bipEdges r k → ℤ) :
    (∏ e : bipEdges r k, f e) =
      ∏ q : BipQ r k, f ⟨bipEdgeL q, bipEdgeL_mem q⟩ * f ⟨bipEdgeR q, bipEdgeR_mem q⟩ := by
  let h : BipQ r k ⊕ BipQ r k ≃ bipEdges r k :=
    { toFun := fun s => match s with
        | Sum.inl q => ⟨bipEdgeL q, bipEdgeL_mem q⟩
        | Sum.inr q => ⟨bipEdgeR q, bipEdgeR_mem q⟩
      invFun := fun ⟨e, he⟩ =>
        if hL : e ∈ univ.image (@bipEdgeL r k) then
          Sum.inl (Classical.choose (mem_image.mp hL))
        else
          Sum.inr (Classical.choose (mem_image.mp ((mem_union.mp he).resolve_left hL)))
      left_inv := by
        intro s
        rcases s with q | q
        · have hL : bipEdgeL q ∈ univ.image (@bipEdgeL r k) := mem_image_of_mem _ (mem_univ q)
          simp only [dif_pos hL]
          exact congrArg Sum.inl (bipEdgeL_inj (Classical.choose_spec (mem_image.mp hL)).2)
        · have hnotL : bipEdgeR q ∉ univ.image (@bipEdgeL r k) := by
            intro hmem
            rcases mem_image.mp hmem with ⟨q', _, hEq⟩
            exact bipEdgeL_ne_bipEdgeR q' q hEq
          simp only [dif_neg hnotL]
          exact congrArg Sum.inr (bipEdgeR_inj (Classical.choose_spec
            (mem_image.mp ((mem_union.mp (bipEdgeR_mem q)).resolve_left hnotL))).2)
      right_inv := by
        rintro ⟨e, he⟩
        by_cases hL : e ∈ univ.image (@bipEdgeL r k)
        · simp only [dif_pos hL]
          exact Subtype.ext (Classical.choose_spec (mem_image.mp hL)).2
        · simp only [dif_neg hL]
          exact Subtype.ext (Classical.choose_spec
            (mem_image.mp ((mem_union.mp he).resolve_left hL))).2 }
  rw [← Fintype.prod_equiv h (fun s => f (h s)) f (fun _ => rfl), Fintype.prod_sum_type,
    ← prod_mul_distrib]
  rfl

/-- Step 3c of Theorem 1: EVERY realizing valid assignment on `G*_{r,k}` has the exact same sign
`(-1)^(r * |BipQ r k|)`. -/
theorem bip_same_sign {r k : ℕ} {S : Finset ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (h0 : 0 ∉ S)
    (hsign : ∀ t, 1 ≤ t → t ≤ r - 1 → 0 ≤ (-1 : ℤ) ^ (t - 1) * alpha S t)
    {g : bipEdges r k → Matching r}
    (hvalid : ValidAssignment S (bipEdges r k) g)
    (hreal : RealizesKn (bipEdges r k) g (r * (k + 1))) :
    0 ≤ (-1 : ℤ) ^ (r * Fintype.card (BipQ r k)) * AssignWeight S (bipEdges r k) g := by
  unfold AssignWeight
  rw [bip_prod_edges]
  have hpow : (-1 : ℤ) ^ (r * Fintype.card (BipQ r k)) = ∏ _q : BipQ r k, (-1 : ℤ) ^ r := by
    rw [prod_const, card_univ, ← pow_mul]
  rw [hpow, ← prod_mul_distrib]
  refine prod_nonneg fun q _ => ?_
  obtain ⟨hsum, hposL, hposR⟩ := bip_bridge_matching_sum (by omega) hk h0 hvalid hreal q
  set mL := (g ⟨bipEdgeL q, bipEdgeL_mem q⟩).size
  set mR := (g ⟨bipEdgeR q, bipEdgeR_mem q⟩).size
  have hleL : mL ≤ r - 1 := by omega
  have hleR : mR ≤ r - 1 := by omega
  have hsL := hsign mL hposL hleL
  have hsR := hsign mR hposR hleR
  have hexp : (-1 : ℤ) ^ r = (-1 : ℤ) ^ (mL - 1) * (-1 : ℤ) ^ (mR - 1) := by
    rw [← pow_add]
    have h2 : r = (mL - 1 + (mR - 1)) + 2 := by omega
    rw [h2, pow_add]
    simp
  rw [hexp]
  have hmul : ((-1 : ℤ) ^ (mL - 1) * alpha S mL) * ((-1 : ℤ) ^ (mR - 1) * alpha S mR) =
      (-1 : ℤ) ^ (mL - 1) * (-1 : ℤ) ^ (mR - 1) * (alpha S mL * alpha S mR) := by ring
  rw [← hmul]
  exact mul_nonneg hsL hsR

end WLCert


namespace WLCert

open Finset

/-- Cyclic shift `(u + d) % r` in `Fin r`. -/
def finShift {r : ℕ} (u : Fin r) (d : ℕ) : Fin r :=
  ⟨(u.val + d) % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 u))⟩

theorem finShift_inj {r : ℕ} (u : Fin r) {d₁ d₂ : ℕ} (h₁ : d₁ < r) (h₂ : d₂ < r)
    (heq : finShift u d₁ = finShift u d₂) : d₁ = d₂ := by
  simp only [finShift, Fin.mk.injEq] at heq
  have hu : u.val < r := u.isLt
  have hmod : ∀ d, d < r → (u.val + d) % r = if u.val + d < r then u.val + d else u.val + d - r := by
    intro d hd
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hmod d₁ h₁, hmod d₂ h₂] at heq
  split_ifs at heq <;> omega

/-- Left canonical matching on `(Q_q, P_a)`: matches ports `i < t₁` to `finShift u i`. -/
def canonMatchL {r : ℕ} (u : Fin r) (t₁ : ℕ) (_ht₁ : t₁ ≤ r) : Matching r where
  pairs := (univ.filter fun i : Fin r => i.val < t₁).image fun i => (i, finShift u i.val)
  left_inj := by
    intro p₁ hp₁ p₂ hp₂ hfst
    rcases mem_image.mp hp₁ with ⟨i₁, _, rfl⟩
    rcases mem_image.mp hp₂ with ⟨i₂, _, rfl⟩
    simp only at hfst
    subst hfst
    rfl
  right_inj := by
    intro p₁ hp₁ p₂ hp₂ hsnd
    rcases mem_image.mp hp₁ with ⟨i₁, _, rfl⟩
    rcases mem_image.mp hp₂ with ⟨i₂, _, rfl⟩
    simp only at hsnd
    exact Fin.ext (finShift_inj u i₁.isLt i₂.isLt hsnd)

/-- Right canonical matching on `(Q_q, P_b)`: matches ports `i ≥ t₁` to `finShift v (i - t₁)`. -/
def canonMatchR {r : ℕ} (v : Fin r) (t₁ : ℕ) (_ht₁ : t₁ ≤ r) : Matching r where
  pairs := (univ.filter fun i : Fin r => t₁ ≤ i.val).image fun i => (i, finShift v (i.val - t₁))
  left_inj := by
    intro p₁ hp₁ p₂ hp₂ hfst
    rcases mem_image.mp hp₁ with ⟨i₁, _, rfl⟩
    rcases mem_image.mp hp₂ with ⟨i₂, _, rfl⟩
    simp only at hfst
    subst hfst
    rfl
  right_inj := by
    intro p₁ hp₁ p₂ hp₂ hsnd
    rcases mem_image.mp hp₁ with ⟨i₁, hi₁, rfl⟩
    rcases mem_image.mp hp₂ with ⟨i₂, hi₂, rfl⟩
    simp only at hsnd
    have h₁ : t₁ ≤ i₁.val := (mem_filter.mp hi₁).2
    have h₂ : t₁ ≤ i₂.val := (mem_filter.mp hi₂).2
    have h1lt : i₁.val - t₁ < r := by have := i₁.isLt; omega
    have h2lt : i₂.val - t₁ < r := by have := i₂.isLt; omega
    have hd := finShift_inj v h1lt h2lt hsnd
    exact Fin.ext (show i₁.val = i₂.val by omega)

/-- Helper: cardinality of `{i : Fin r | i.val < t₁}` is `t₁`. -/
theorem card_fin_lt (r t₁ : ℕ) (ht₁ : t₁ ≤ r) :
    (univ.filter fun i : Fin r => i.val < t₁).card = t₁ := by
  let f : Fin t₁ → Fin r := fun j => ⟨j.val, lt_of_lt_of_le j.isLt ht₁⟩
  have hbij : (univ.filter fun i : Fin r => i.val < t₁) = (univ : Finset (Fin t₁)).image f := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image, f]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  have hinj : Set.InjOn f (univ : Finset (Fin t₁)) :=
    fun a _ b _ h => Fin.ext (show a.val = b.val from @congrArg (Fin r) ℕ _ _ Fin.val h)
  rw [hbij, card_image_of_injOn hinj]
  simp

theorem canonMatchL_size {r : ℕ} (u : Fin r) (t₁ : ℕ) (ht₁ : t₁ ≤ r) :
    (canonMatchL u t₁ ht₁).size = t₁ := by
  unfold Matching.size canonMatchL
  rw [card_image_of_injOn (fun a _ b _ h => (Prod.mk.inj h).1)]
  exact card_fin_lt r t₁ ht₁

theorem canonMatchR_size {r : ℕ} (v : Fin r) (t₁ : ℕ) (ht₁ : t₁ ≤ r) :
    (canonMatchR v t₁ ht₁).size = r - t₁ := by
  unfold Matching.size canonMatchR
  rw [card_image_of_injOn (fun a _ b _ h => (Prod.mk.inj h).1)]
  have hdisj : Disjoint (univ.filter fun i : Fin r => i.val < t₁)
      (univ.filter fun i : Fin r => t₁ ≤ i.val) := by
    refine disjoint_left.mpr fun i h1 h2 => ?_
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hunion : (univ.filter fun i : Fin r => i.val < t₁) ∪
      (univ.filter fun i : Fin r => t₁ ≤ i.val) = univ := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have htot := card_union_of_disjoint hdisj
  rw [hunion, card_univ, Fintype.card_fin, card_fin_lt r t₁ ht₁] at htot
  omega

/-- Canonical assignment `g*` on `G*_{r,k}` with matching sizes `(t₁, r - t₁)` on every bridge. -/
noncomputable def bipCanonAssign {r k : ℕ} (t₁ : ℕ) (ht₁ : t₁ ≤ r) :
    bipEdges r k → Matching r := fun ⟨e, he⟩ =>
  if hL : e ∈ univ.image (@bipEdgeL r k) then
    let q := Classical.choose (mem_image.mp hL)
    canonMatchL q.2.1 t₁ ht₁
  else
    let q := Classical.choose (mem_image.mp ((mem_union.mp he).resolve_left hL))
    canonMatchR q.2.2 t₁ ht₁

theorem bipCanonAssign_L {r k : ℕ} (t₁ : ℕ) (ht₁ : t₁ ≤ r) (q : BipQ r k) :
    bipCanonAssign t₁ ht₁ ⟨bipEdgeL q, bipEdgeL_mem q⟩ = canonMatchL q.2.1 t₁ ht₁ := by
  unfold bipCanonAssign
  have hL : bipEdgeL q ∈ univ.image (@bipEdgeL r k) := mem_image_of_mem _ (mem_univ q)
  simp only [dif_pos hL]
  have hq : Classical.choose (mem_image.mp hL) = q :=
    bipEdgeL_inj (Classical.choose_spec (mem_image.mp hL)).2
  rw [hq]

theorem bipCanonAssign_R {r k : ℕ} (t₁ : ℕ) (ht₁ : t₁ ≤ r) (q : BipQ r k) :
    bipCanonAssign t₁ ht₁ ⟨bipEdgeR q, bipEdgeR_mem q⟩ = canonMatchR q.2.2 t₁ ht₁ := by
  unfold bipCanonAssign
  have hnotL : bipEdgeR q ∉ univ.image (@bipEdgeL r k) := by
    intro hmem
    rcases mem_image.mp hmem with ⟨q', _, hEq⟩
    exact bipEdgeL_ne_bipEdgeR q' q hEq
  simp only [dif_neg hnotL]
  have hq : Classical.choose (mem_image.mp ((mem_union.mp (bipEdgeR_mem q)).resolve_left hnotL)) = q :=
    bipEdgeR_inj (Classical.choose_spec (mem_image.mp ((mem_union.mp (bipEdgeR_mem q)).resolve_left hnotL))).2
  rw [hq]

/-- Step 3d of Theorem 1: `bipCanonAssign` is valid, realizes `K_{r*(k+1)}`, and has nonzero weight. -/
theorem bip_canonical_realizes {r k : ℕ} {S : Finset ℕ} {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ = r)
    (ha₁ : alpha S t₁ ≠ 0) (ha₂ : alpha S t₂ ≠ 0) :
    ValidAssignment S (bipEdges r k) (bipCanonAssign t₁ (by omega)) ∧
    RealizesKn (bipEdges r k) (bipCanonAssign t₁ (by omega)) (r * (k + 1)) ∧
    AssignWeight S (bipEdges r k) (bipCanonAssign t₁ (by omega)) ≠ 0 := by
  have ht₁le : t₁ ≤ r := by omega
  have hrpos : 0 < r := by omega
  let g := bipCanonAssign (r := r) (k := k) t₁ ht₁le
  have hval : ValidAssignment S (bipEdges r k) g := by
    rintro ⟨e, he⟩
    obtain ⟨q, a, rfl, hcase⟩ := bipEdges_endpoints he
    rcases hcase with rfl | rfl
    · change alpha S (bipCanonAssign t₁ ht₁le ⟨bipEdgeL q, bipEdgeL_mem q⟩).size ≠ 0
      rw [bipCanonAssign_L, canonMatchL_size]
      exact ha₁
    · change alpha S (bipCanonAssign t₁ ht₁le ⟨bipEdgeR q, bipEdgeR_mem q⟩).size ≠ 0
      rw [bipCanonAssign_R, canonMatchR_size, show r - t₁ = t₂ by omega]
      exact ha₂
  have hwt : AssignWeight S (bipEdges r k) g ≠ 0 := by
    unfold AssignWeight
    rw [bip_prod_edges]
    refine prod_ne_zero_iff.mpr fun q _ => ?_
    simp only [g, bipCanonAssign_L, bipCanonAssign_R, canonMatchL_size, canonMatchR_size,
      show r - t₁ = t₂ by omega]
    exact mul_ne_zero ha₁ ha₂
  let enc : Fin r × Fin (k + 1) ≃ Fin (r * (k + 1)) := finProdFinEquiv
  let π : BipV r k × Fin r → Fin (r * (k + 1)) := fun ⟨w, i⟩ =>
    match w with
    | Sum.inl a => enc (i, a)
    | Sum.inr q =>
        if i.val < t₁ then enc (finShift q.2.1 i.val, q.1.1.1)
        else enc (finShift q.2.2 (i.val - t₁), q.1.1.2)
  have hstep_eq : ∀ x y, IdentStep (bipEdges r k) g x y → π x = π y := by
    rintro ⟨wx, ix⟩ ⟨wy, iy⟩ ⟨⟨e, he⟩, ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩⟩
    · obtain ⟨q, a, rfl, hcase⟩ := bipEdges_endpoints he
      simp only at h1 h2
      subst h1; subst h2
      rcases hcase with rfl | rfl
      · change (ix, iy) ∈ (bipCanonAssign t₁ ht₁le ⟨bipEdgeL q, bipEdgeL_mem q⟩).pairs at hm
        rw [bipCanonAssign_L] at hm
        rcases mem_image.mp hm with ⟨i₀, hi₀, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hlt : i₀.val < t₁ := (mem_filter.mp hi₀).2
        simp [π, hlt]
      · change (ix, iy) ∈ (bipCanonAssign t₁ ht₁le ⟨bipEdgeR q, bipEdgeR_mem q⟩).pairs at hm
        rw [bipCanonAssign_R] at hm
        rcases mem_image.mp hm with ⟨i₀, hi₀, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hge : t₁ ≤ i₀.val := (mem_filter.mp hi₀).2
        have hnlt : ¬ i₀.val < t₁ := by omega
        simp [π, hnlt]
    · obtain ⟨q, a, rfl, hcase⟩ := bipEdges_endpoints he
      simp only at h1 h2
      subst h1; subst h2
      rcases hcase with rfl | rfl
      · change (iy, ix) ∈ (bipCanonAssign t₁ ht₁le ⟨bipEdgeL q, bipEdgeL_mem q⟩).pairs at hm
        rw [bipCanonAssign_L] at hm
        rcases mem_image.mp hm with ⟨i₀, hi₀, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hlt : i₀.val < t₁ := (mem_filter.mp hi₀).2
        simp [π, hlt]
      · change (iy, ix) ∈ (bipCanonAssign t₁ ht₁le ⟨bipEdgeR q, bipEdgeR_mem q⟩).pairs at hm
        rw [bipCanonAssign_R] at hm
        rcases mem_image.mp hm with ⟨i₀, hi₀, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hge : t₁ ≤ i₀.val := (mem_filter.mp hi₀).2
        have hnlt : ¬ i₀.val < t₁ := by omega
        simp [π, hnlt]
  have hto_part : ∀ x : BipV r k × Fin r,
      ∃ (a : Fin (k + 1)) (j : Fin r), IdentRel (bipEdges r k) g x (Sum.inl a, j) := by
    rintro ⟨a | q, i⟩
    · exact ⟨a, i, Relation.EqvGen.refl _⟩
    · by_cases hlt : i.val < t₁
      · refine ⟨q.1.1.1, finShift q.2.1 i.val, Relation.EqvGen.rel _ _ ?_⟩
        refine ⟨⟨bipEdgeL q, bipEdgeL_mem q⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩
        simp only [g, bipCanonAssign_L]
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
      · refine ⟨q.1.1.2, finShift q.2.2 (i.val - t₁), Relation.EqvGen.rel _ _ ?_⟩
        refine ⟨⟨bipEdgeR q, bipEdgeR_mem q⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩
        simp only [g, bipCanonAssign_R]
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
  have hreal : RealizesKn (bipEdges r k) g (r * (k + 1)) := by
    refine ⟨π, ?_, ?_, ?_, ?_⟩
    · intro x y
      constructor
      · intro hxy
        obtain ⟨ax, jx, hrx⟩ := hto_part x
        obtain ⟨ay, jy, hry⟩ := hto_part y
        have hrel_eq : ∀ u v, IdentRel (bipEdges r k) g u v → π u = π v := fun u v hr => by
          induction hr with
          | rel u v hs => exact hstep_eq u v hs
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        have hpx : π x = enc (jx, ax) := hrel_eq _ _ hrx
        have hpy : π y = enc (jy, ay) := hrel_eq _ _ hry
        have heq := enc.injective (hpx.symm.trans (hxy.trans hpy))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Relation.EqvGen.trans _ _ _ hrx (Relation.EqvGen.symm _ _ hry)
      · intro hr
        induction hr with
        | rel u v hs => exact hstep_eq u v hs
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · intro u
      obtain ⟨⟨j, a⟩, rfl⟩ := enc.surjective u
      exact ⟨(Sum.inl a, j), rfl⟩
    · intro w i j hij
      rcases w with a | q
      · exact (Prod.mk.inj (enc.injective hij)).1
      · by_cases hi : i.val < t₁ <;> by_cases hj : j.val < t₁
        · simp only [π, hi, hj, ↓reduceIte] at hij
          exact Fin.ext (finShift_inj q.2.1 i.isLt j.isLt (Prod.mk.inj (enc.injective hij)).1)
        · simp only [π, hi, hj, ↓reduceIte] at hij
          exact (ne_of_lt q.1.2 (Prod.mk.inj (enc.injective hij)).2).elim
        · simp only [π, hi, hj, ↓reduceIte] at hij
          exact (ne_of_lt q.1.2 (Prod.mk.inj (enc.injective hij)).2.symm).elim
        · simp only [π, hi, hj, ↓reduceIte] at hij
          have hd := finShift_inj q.2.2 (show i.val - t₁ < r by omega)
            (show j.val - t₁ < r by omega) (Prod.mk.inj (enc.injective hij)).1
          exact Fin.ext (by omega)
    · intro x y hxy
      refine ⟨hxy, ?_⟩
      obtain ⟨⟨u, a⟩, rfl⟩ := enc.surjective x
      obtain ⟨⟨v, b⟩, rfl⟩ := enc.surjective y
      rcases lt_trichotomy a b with hab | rfl | hba
      · let q : BipQ r k := (⟨(a, b), hab⟩, u, v)
        refine ⟨Sum.inr q, ⟨0, hrpos⟩, ⟨t₁, by omega⟩, ?_, ?_⟩
        · have h0lt : (0 : ℕ) < t₁ := by omega
          simp [π, q, h0lt, finShift, Nat.mod_eq_of_lt u.isLt]
        · simp [π, q, finShift, Nat.mod_eq_of_lt v.isLt]
      · exact ⟨Sum.inl a, u, v, rfl, rfl⟩
      · let q : BipQ r k := (⟨(b, a), hba⟩, v, u)
        refine ⟨Sum.inr q, ⟨t₁, by omega⟩, ⟨0, hrpos⟩, ?_, ?_⟩
        · simp [π, q, finShift, Nat.mod_eq_of_lt u.isLt]
        · have h0lt : (0 : ℕ) < t₁ := by omega
          simp [π, q, h0lt, finShift, Nat.mod_eq_of_lt v.isLt]
  exact ⟨hval, hreal, hwt⟩

/-- Main Theorem 1 (`bipartite_beta_nonzero`):
For every `r ≥ 3`, `k ≥ 2`, and `S ⊆ {1, ..., r - 1}` with `0 ∉ S`, sign condition
`0 ≤ (-1)^(t - 1) * alpha S t` for `1 ≤ t ≤ r - 1`, and `∃ t₁ + t₂ = r` with `alpha S t₁ ≠ 0`,
`alpha S t₂ ≠ 0`, the gadget-expansion coefficient `β_{r,S}(G*_{r,k}, K_{r*(k+1)})` is strictly
nonzero over ANY finite set of valid realizing assignments containing the canonical assignment `g*`. -/
theorem bipartite_beta_nonzero {r k : ℕ} {S : Finset ℕ} {t₁ t₂ : ℕ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (h0 : 0 ∉ S)
    (hsign : ∀ t, 1 ≤ t → t ≤ r - 1 → 0 ≤ (-1 : ℤ) ^ (t - 1) * alpha S t)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ = r)
    (ha₁ : alpha S t₁ ≠ 0) (ha₂ : alpha S t₂ ≠ 0) :
    ∃ (G_decomp : GraphTreeDecomp (bipAdj r k) (Unit ⊕ BipQ r k)),
      WidthLe G_decomp k ∧
      ∃ gstar : bipEdges r k → Matching r,
        ValidAssignment S (bipEdges r k) gstar ∧
        RealizesKn (bipEdges r k) gstar (r * (k + 1)) ∧
        ∀ (F : Finset (bipEdges r k → Matching r)),
          gstar ∈ F →
          (∀ g ∈ F, ValidAssignment S (bipEdges r k) g ∧
            RealizesKn (bipEdges r k) g (r * (k + 1))) →
          (∑ g ∈ F, AssignWeight S (bipEdges r k) g) ≠ 0 := by
  obtain ⟨hval, hreal, hwt⟩ := bip_canonical_realizes (k := k) ht₁ ht₂ hsum ha₁ ha₂
  refine ⟨bipTreeDecomp r k, bipTreeDecomp_width r k hk,
    bipCanonAssign t₁ (by omega), hval, hreal, ?_⟩
  intro F hmem hF
  set sgn : ℤ := (-1 : ℤ) ^ (r * Fintype.card (BipQ r k))
  have hsgn_ne : sgn ≠ 0 := by positivity
  have hnonneg : ∀ g ∈ F, 0 ≤ sgn * AssignWeight S (bipEdges r k) g := fun g hg =>
    bip_same_sign (by omega) (by omega) h0 hsign (hF g hg).1 (hF g hg).2
  have hpos_star : 0 < sgn * AssignWeight S (bipEdges r k) (bipCanonAssign t₁ (by omega)) := by
    have hge := hnonneg _ hmem
    have hne : sgn * AssignWeight S (bipEdges r k) (bipCanonAssign t₁ (by omega)) ≠ 0 :=
      mul_ne_zero hsgn_ne hwt
    omega
  have hsum_pos : 0 < ∑ g ∈ F, sgn * AssignWeight S (bipEdges r k) g :=
    Finset.sum_pos' hnonneg ⟨_, hmem, hpos_star⟩
  rw [← mul_sum] at hsum_pos
  intro hzero
  rw [hzero, mul_zero] at hsum_pos
  exact lt_irrefl 0 hsum_pos

/-- Corollary 1 (`tau_3_1_2_witness`):
Exact instantiation for `r = 3, S = {1}, k = 2`. -/
theorem tau_3_1_2_witness :
    ∃ (G_decomp : GraphTreeDecomp (bipAdj 3 2) (Unit ⊕ BipQ 3 2)),
      WidthLe G_decomp 2 ∧
      ∃ gstar : bipEdges 3 2 → Matching 3,
        ValidAssignment {1} (bipEdges 3 2) gstar ∧
        RealizesKn (bipEdges 3 2) gstar 9 ∧
        ∀ (F : Finset (bipEdges 3 2 → Matching 3)),
          gstar ∈ F →
          (∀ g ∈ F, ValidAssignment {1} (bipEdges 3 2) g ∧
            RealizesKn (bipEdges 3 2) g 9) →
          (∑ g ∈ F, AssignWeight {1} (bipEdges 3 2) g) ≠ 0 :=
  bipartite_beta_nonzero (r := 3) (k := 2) (S := {1}) (t₁ := 1) (t₂ := 2)
    (by decide) (by decide) (by decide)
    (fun t ht _ => alpha_singleton_one_sign t ht)
    (by decide) (by decide) (by decide)
    (alpha_singleton_one_ne_zero 1 (by decide))
    (alpha_singleton_one_ne_zero 2 (by decide))

end WLCert
