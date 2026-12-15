import WLTransferPath

/-!
# Section 6: Universal noncancellation witness

Builds the combinatorial witness for the lower bound for every `r ≥ 2`, EVERY `k ≥ 2`, and EVERY nonempty
`S ⊆ {1, ..., r - 1}` — with ZERO sign condition and ZERO divisibility condition:

Let `s = min S ∈ {1, ..., r - 1}`, `d = r - s ∈ {1, ..., r - 1}`,
`L = ⌈r / d⌉ = (r + d - 1) / d ≥ 2`, and `Δ = L * d - r ∈ {0, ..., d - 1}`.
On the path witness graph `G^path_{r, k, L}` (which has `tw(G^path_{r, k, L}) ≤ k` by
`pathTreeDecomp_width`), we construct an explicit target graph `γ*` on
`UnivW r k Δ = (Fin (k + 1) × Fin r) ⊕ (BipQ r k × Fin Δ)` such that:
1. `γ*` is a simple loopless graph containing `K_{r*(k+1)}` as a subgraph on the core
   `Fin (k + 1) × Fin r` (hence `tw(γ*) ≥ r*k + r - 1`);
2. A canonical valid gadget assignment `g*` uses ONLY size-`s` matchings (`α_s = +1`)
   and realizes `γ*`;
3. EVERY valid gadget assignment `g` realizing `γ*` MUST use ONLY size-`s` matchings on
   EVERY edge (hence `AssignWeight S (pathEdges r k L) g = +1` for ALL realizing `g`);
4. Therefore `β_{r,S}(G^path_{r,k,L}, γ*) ≥ 1 > 0`!

Section 7 proves the indicator identity and the decomposition lemma. Contracting any
edge subset and keeping any loop-free edge subset of a graph of treewidth `≤ k` yields
a minor of treewidth `≤ k`. ComplementTransfer separately proves the implication for WL-equivalence
for every k in the original HomIndist framework.
-/

namespace WLCert

open Finset

/-- Two different target labels are adjacent iff they co-occur in a source block.
This is the polymorphic version of QuotientAdj. -/
def QuotientGraphAdj {V W : Type} {r : ℕ} (π : V × Fin r → W) (u v : W) : Prop :=
  u ≠ v ∧ ∃ (w : V) (i j : Fin r), π (w, i) = u ∧ π (w, j) = v

/-- Realization of an arbitrary target simple graph `(W, adjH)` by gadget assignment `g`. -/
def RealizesGraph {V W : Type} {r : ℕ} (E : Finset (V × V)) (g : E → Matching r)
    (adjH : W → W → Prop) : Prop :=
  ∃ π : V × Fin r → W,
    (∀ x y, π x = π y ↔ IdentRel E g x y) ∧
    (∀ u : W, ∃ x, π x = u) ∧
    (∀ (w : V) (i j : Fin r), π (w, i) = π (w, j) → i = j) ∧
    (∀ u v : W, adjH u v ↔ QuotientGraphAdj π u v)

/-- Target vertex set of `γ*`: `r*(k+1)` core vertices forming `K_{r*(k+1)}` plus
`Δ` private vertices per path `q ∈ BipQ r k`. -/
abbrev UnivW (r k Δ : ℕ) := (Fin (k + 1) × Fin r) ⊕ (BipQ r k × Fin Δ)

/-- Canonical vertex labeling along path `q` at step `t ∈ Fin (L + 1)` and port `i ∈ Fin r`. -/
def univLabel {r k s d L Δ : ℕ} (hrem : (L - 1) * d = s + Δ)
    (q : BipQ r k) (t : Fin (L + 1)) (i : Fin r) : UnivW r k Δ :=
  if _h0 : t.val = 0 then Sum.inl (q.1.1.1, i)
  else if _hL : t.val = L then Sum.inl (q.1.1.2, i)
  else if _hlt : i.val < (L - t.val) * d then
    if _hs : i.val < s then Sum.inl (q.1.1.1, finShift q.2.1 i.val)
    else Sum.inr (q, ⟨i.val - s, by
      have hle : (L - t.val) * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega⟩)
  else Sum.inl (q.1.1.2, finShift q.2.2 (i.val - (L - t.val) * d))

theorem univLabel_zero {r k s d L Δ : ℕ} (hrem : (L - 1) * d = s + Δ)
    (q : BipQ r k) (t : Fin (L + 1)) (h0 : t.val = 0) (i : Fin r) :
    univLabel hrem q t i = Sum.inl (q.1.1.1, i) := by
  simp [univLabel, h0]

theorem univLabel_last {r k s d L Δ : ℕ} (hL : 1 ≤ L) (hrem : (L - 1) * d = s + Δ)
    (q : BipQ r k) (t : Fin (L + 1)) (ht : t.val = L) (i : Fin r) :
    univLabel hrem q t i = Sum.inl (q.1.1.2, i) := by
  have h0 : t.val ≠ 0 := by omega
  rw [univLabel, dif_neg h0, dif_pos ht]

theorem univLabel_mid {r k s d L Δ : ℕ} (hrem : (L - 1) * d = s + Δ)
    (q : BipQ r k) (t : Fin (L + 1)) (h0 : t.val ≠ 0) (hL : t.val ≠ L) (i : Fin r) :
    univLabel hrem q t i =
      if _hlt : i.val < (L - t.val) * d then
        if _hs : i.val < s then Sum.inl (q.1.1.1, finShift q.2.1 i.val)
        else Sum.inr (q, ⟨i.val - s, by
          have hle : (L - t.val) * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega⟩)
      else Sum.inl (q.1.1.2, finShift q.2.2 (i.val - (L - t.val) * d)) := by
  rw [univLabel, dif_neg h0, dif_neg hL]

theorem univLabel_inj {r k s d L Δ : ℕ} (hL : 1 ≤ L) (hrem : (L - 1) * d = s + Δ)
    (q : BipQ r k) (t : Fin (L + 1)) :
    Function.Injective (univLabel hrem q t) := by
  intro i j hij
  by_cases h0 : t.val = 0
  · rw [univLabel_zero hrem q t h0, univLabel_zero hrem q t h0] at hij
    exact (Prod.mk.inj (Sum.inl.inj hij)).2
  · by_cases htL : t.val = L
    · rw [univLabel_last hL hrem q t htL, univLabel_last hL hrem q t htL] at hij
      exact (Prod.mk.inj (Sum.inl.inj hij)).2
    · rw [univLabel_mid hrem q t h0 htL, univLabel_mid hrem q t h0 htL] at hij
      by_cases hi : i.val < (L - t.val) * d <;> by_cases hj : j.val < (L - t.val) * d
      · simp only [hi, hj, ↓reduceDIte] at hij
        by_cases his : i.val < s <;> by_cases hjs : j.val < s
        · simp only [his, hjs, ↓reduceDIte] at hij
          exact Fin.ext (finShift_inj q.2.1 i.isLt j.isLt (Prod.mk.inj (Sum.inl.inj hij)).2)
        · simp only [his, hjs, ↓reduceDIte] at hij
          exact (Sum.inl_ne_inr hij).elim
        · simp only [his, hjs, ↓reduceDIte] at hij
          exact (Sum.inr_ne_inl hij).elim
        · simp only [his, hjs, ↓reduceDIte] at hij
          have hfin := (Prod.mk.inj (Sum.inr.inj hij)).2
          have hv : i.val - s = j.val - s := @congrArg (Fin Δ) ℕ _ _ Fin.val hfin
          exact Fin.ext (by omega)
      · simp only [hi, hj, ↓reduceDIte] at hij
        by_cases his : i.val < s
        · simp only [his, ↓reduceDIte] at hij
          exact (ne_of_lt q.1.2 (Prod.mk.inj (Sum.inl.inj hij)).1).elim
        · simp only [his, ↓reduceDIte] at hij
          exact (Sum.inr_ne_inl hij).elim
      · simp only [hi, hj, ↓reduceDIte] at hij
        by_cases hjs : j.val < s
        · simp only [hjs, ↓reduceDIte] at hij
          exact (ne_of_lt q.1.2 (Prod.mk.inj (Sum.inl.inj hij)).1.symm).elim
        · simp only [hjs, ↓reduceDIte] at hij
          exact (Sum.inl_ne_inr hij).elim
      · simp only [hi, hj, ↓reduceDIte] at hij
        have h1 : i.val - (L - t.val) * d < r := by have := i.isLt; omega
        have h2 : j.val - (L - t.val) * d < r := by have := j.isLt; omega
        have heq := finShift_inj q.2.2 h1 h2 (Prod.mk.inj (Sum.inl.inj hij)).2
        exact Fin.ext (show i.val = j.val by omega)

/-- Canonical quotient map `univPi : PathV r k L × Fin r → UnivW r k Δ`. -/
def univPi {r k s d L Δ : ℕ} (hrem : (L - 1) * d = s + Δ) :
    PathV r k L × Fin r → UnivW r k Δ := fun ⟨w, i⟩ =>
  match w with
  | Sum.inl a => Sum.inl (a, i)
  | Sum.inr (q, j) => univLabel hrem q ⟨j.val + 1, by have := j.isLt; omega⟩ i

theorem univPi_node {r k s d L Δ : ℕ} (hL : 1 ≤ L) (hrem : (L - 1) * d = s + Δ)
    (q : BipQ r k) (t : Fin (L + 1)) (i : Fin r) :
    univPi hrem (pathNode q t, i) = univLabel hrem q t i := by
  by_cases h0 : t.val = 0
  · rw [pathNode_zero q t h0, univLabel_zero hrem q t h0]; rfl
  · by_cases htL : t.val = L
    · rw [pathNode_last hL q t htL, univLabel_last hL hrem q t htL]; rfl
    · rw [pathNode_mid q t h0 htL]
      have htlt := t.isLt
      have hteq : (⟨t.val - 1 + 1, by omega⟩ : Fin (L + 1)) = t := Fin.ext (by dsimp; omega)
      dsimp only [univPi]
      rw [hteq]

/-- Target graph adjacency `univAdj`: the quotient adjacency induced by `univPi`. -/
def univAdj {r k s d L Δ : ℕ} (hrem : (L - 1) * d = s + Δ) :
    UnivW r k Δ → UnivW r k Δ → Prop :=
  QuotientGraphAdj (univPi hrem)

theorem univAdj_irrefl {r k s d L Δ : ℕ} (hrem : (L - 1) * d = s + Δ) (u : UnivW r k Δ) :
    ¬ univAdj (r := r) (k := k) hrem u u := fun h => h.1 rfl

theorem univAdj_symm {r k s d L Δ : ℕ} (hrem : (L - 1) * d = s + Δ) {u v : UnivW r k Δ}
    (h : univAdj (r := r) (k := k) hrem u v) : univAdj (r := r) (k := k) hrem v u := by
  obtain ⟨hne, w, i, j, hi, hj⟩ := h
  exact ⟨hne.symm, w, j, i, hj, hi⟩

/-- Core clique property: ALL pairs of distinct core vertices in `Fin (k + 1) × Fin r`
are adjacent in `γ*` (so `γ*` contains `K_{r*(k+1)}` as a subgraph, hence `tw(γ*) ≥ r*k + r - 1`). -/
theorem univAdj_core_clique {r k s d L Δ : ℕ}
    (hs : 1 ≤ s) (hL : 2 ≤ L) (hΔlt : Δ < d) (hrem : (L - 1) * d = s + Δ)
    (hsd : s + d = r)
    (x y : Fin (k + 1) × Fin r) (hxy : x ≠ y) :
    univAdj (r := r) (k := k) hrem (Sum.inl x) (Sum.inl y) := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  refine ⟨fun h => hxy (Sum.inl.inj h), ?_⟩
  have hrpos : 0 < r := by omega
  have h1lt : (L - 1) * d < r := by omega
  rcases lt_trichotomy a b with hab | rfl | hba
  · let q : BipQ r k := (⟨(a, b), hab⟩, u, v)
    refine ⟨Sum.inr (q, ⟨0, by omega⟩), ⟨0, hrpos⟩, ⟨(L - 1) * d, h1lt⟩, ?_, ?_⟩
    · change univLabel hrem q ⟨1, by omega⟩ ⟨0, hrpos⟩ = Sum.inl (a, u)
      rw [univLabel_mid hrem q _ (by dsimp; omega) (by dsimp; omega)]
      have h0lt : (0 : ℕ) < (L - 1) * d := by omega
      have h0s : (0 : ℕ) < s := by omega
      simp [h0lt, h0s, q, finShift, Nat.mod_eq_of_lt u.isLt]
    · change univLabel hrem q ⟨1, by omega⟩ ⟨(L - 1) * d, h1lt⟩ = Sum.inl (b, v)
      rw [univLabel_mid hrem q _ (by dsimp; omega) (by dsimp; omega)]
      simp [q, finShift, Nat.mod_eq_of_lt v.isLt]
  · exact ⟨Sum.inl a, u, v, rfl, rfl⟩
  · let q : BipQ r k := (⟨(b, a), hba⟩, v, u)
    refine ⟨Sum.inr (q, ⟨0, by omega⟩), ⟨(L - 1) * d, h1lt⟩, ⟨0, hrpos⟩, ?_, ?_⟩
    · change univLabel hrem q ⟨1, by omega⟩ ⟨(L - 1) * d, h1lt⟩ = Sum.inl (a, u)
      rw [univLabel_mid hrem q _ (by dsimp; omega) (by dsimp; omega)]
      simp [q, finShift, Nat.mod_eq_of_lt u.isLt]
    · change univLabel hrem q ⟨1, by omega⟩ ⟨0, hrpos⟩ = Sum.inl (b, v)
      rw [univLabel_mid hrem q _ (by dsimp; omega) (by dsimp; omega)]
      have h0lt : (0 : ℕ) < (L - 1) * d := by omega
      have h0s : (0 : ℕ) < s := by omega
      simp [h0lt, h0s, q, finShift, Nat.mod_eq_of_lt v.isLt]

/-- Canonical matching on edge `(q, t)` identifying ports with equal `univLabel`. -/
def univStepMatch {r k s d L Δ : ℕ} (hL : 1 ≤ L) (hrem : (L - 1) * d = s + Δ)
    (q : BipQ r k) (t : Fin L) : Matching r where
  pairs := univ.filter fun p : Fin r × Fin r =>
    univLabel hrem q t.castSucc p.1 = univLabel hrem q t.succ p.2
  left_inj := by
    intro p₁ hp₁ p₂ hp₂ hfst
    have h1 := (mem_filter.mp hp₁).2
    have h2 := (mem_filter.mp hp₂).2
    rw [hfst] at h1
    exact univLabel_inj hL hrem q t.succ (h1.symm.trans h2)
  right_inj := by
    intro p₁ hp₁ p₂ hp₂ hsnd
    have h1 := (mem_filter.mp hp₁).2
    have h2 := (mem_filter.mp hp₂).2
    rw [hsnd] at h1
    exact univLabel_inj hL hrem q t.castSucc (h1.trans h2.symm)

/-- Every canonical edge matching has size EXACTLY `s`! -/
theorem univStepMatch_size {r k s d L Δ : ℕ}
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hL : 2 ≤ L) (hΔlt : Δ < d)
    (hrem : (L - 1) * d = s + Δ) (hsd : s + d = r)
    (q : BipQ r k) (t : Fin L) :
    (univStepMatch (by omega) hrem q t).size = s := by
  have hL1 : 1 ≤ L := by omega
  let f1 := univLabel hrem q t.castSucc
  let f2 := univLabel hrem q t.succ
  have hinj1 := univLabel_inj hL1 hrem q t.castSucc
  have hinj2 := univLabel_inj hL1 hrem q t.succ
  have hcard_eq : (univStepMatch hL1 hrem q t).size =
      ((univ.image f1) ∩ (univ.image f2)).card := by
    unfold Matching.size univStepMatch
    have hmap : ((univ.filter fun p : Fin r × Fin r => f1 p.1 = f2 p.2).image fun p => f1 p.1) =
        (univ.image f1) ∩ (univ.image f2) := by
      ext z
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter]
      constructor
      · rintro ⟨⟨i, j⟩, hij, rfl⟩; exact ⟨⟨i, rfl⟩, ⟨j, hij.symm⟩⟩
      · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩; exact ⟨(i, j), hj.symm, rfl⟩
    rw [← hmap]
    refine (card_image_of_injOn ?_).symm
    intro p₁ hp₁ p₂ hp₂ hfeq
    have h1 : p₁.1 = p₂.1 := hinj1 hfeq
    have h2 : p₁.2 = p₂.2 := hinj2 ((mem_filter.mp hp₁).2.symm.trans (hfeq.trans (mem_filter.mp hp₂).2))
    exact Prod.ext h1 h2
  rw [hcard_eq]
  -- Three clean disjoint families of subsets of UnivW r k Δ:
  let Va (n : ℕ) : Finset (UnivW r k Δ) :=
    (univ.filter fun i : Fin r => i.val < n).image fun i => Sum.inl (q.1.1.1, finShift q.2.1 i.val)
  let Priv (n : ℕ) : Finset (UnivW r k Δ) :=
    (univ.filter fun j : Fin Δ => s + j.val < n).image fun j => Sum.inr (q, j)
  let Vb (n : ℕ) : Finset (UnivW r k Δ) :=
    (univ.filter fun i : Fin r => i.val < n).image fun i => Sum.inl (q.1.1.2, finShift q.2.2 i.val)
  have hVa_card : ∀ n ≤ r, (Va n).card = n := fun n hn => by
    rw [card_image_of_injOn (fun a _ b _ h => Fin.ext (finShift_inj q.2.1 a.isLt b.isLt (Prod.mk.inj (Sum.inl.inj h)).2))]
    exact card_fin_lt r n hn
  have hVb_card : ∀ n ≤ r, (Vb n).card = n := fun n hn => by
    rw [card_image_of_injOn (fun a _ b _ h => Fin.ext (finShift_inj q.2.2 a.isLt b.isLt (Prod.mk.inj (Sum.inl.inj h)).2))]
    exact card_fin_lt r n hn
  have hPriv_card : ∀ n ≤ s + Δ, (Priv n).card = n - s := fun n hn => by
    rw [card_image_of_injOn (fun a _ b _ h => (Prod.mk.inj (Sum.inr.inj h)).2)]
    have hfilt : (univ.filter fun j : Fin Δ => s + j.val < n) =
        (univ.filter fun j : Fin Δ => j.val < n - s) := by
      ext j; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hfilt]
    exact card_fin_lt Δ (n - s) (by omega)
  have hdisj_Va_Priv : ∀ n₁ n₂, Disjoint (Va n₁) (Priv n₂) := fun n₁ n₂ =>
    disjoint_left.mpr fun z h1 h2 => by
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, h2'⟩
      exact Sum.inr_ne_inl h2'
  have hdisj_Va_Vb : ∀ n₁ n₂, Disjoint (Va n₁) (Vb n₂) := fun n₁ n₂ =>
    disjoint_left.mpr fun z h1 h2 => by
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, h2'⟩
      exact ne_of_lt q.1.2 (Prod.mk.inj (Sum.inl.inj h2')).1.symm
  have hdisj_Priv_Vb : ∀ n₁ n₂, Disjoint (Priv n₁) (Vb n₂) := fun n₁ n₂ =>
    disjoint_left.mpr fun z h1 h2 => by
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, h2'⟩
      exact Sum.inl_ne_inr h2'
  have hVa_inter : ∀ n₁ n₂, Va n₁ ∩ Va n₂ = Va (min n₁ n₂) := fun n₁ n₂ => by
    ext z; simp only [mem_inter, Va, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i₁, h1, rfl⟩, ⟨i₂, h2, heq⟩⟩
      have hi : i₁ = i₂ := Fin.ext (finShift_inj q.2.1 i₁.isLt i₂.isLt (Prod.mk.inj (Sum.inl.inj heq)).2.symm)
      subst hi; exact ⟨i₁, lt_min h1 h2, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, lt_of_lt_of_le h (min_le_left _ _), rfl⟩, ⟨i, lt_of_lt_of_le h (min_le_right _ _), rfl⟩⟩
  have hVb_inter : ∀ n₁ n₂, Vb n₁ ∩ Vb n₂ = Vb (min n₁ n₂) := fun n₁ n₂ => by
    ext z; simp only [mem_inter, Vb, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i₁, h1, rfl⟩, ⟨i₂, h2, heq⟩⟩
      have hi : i₁ = i₂ := Fin.ext (finShift_inj q.2.2 i₁.isLt i₂.isLt (Prod.mk.inj (Sum.inl.inj heq)).2.symm)
      subst hi; exact ⟨i₁, lt_min h1 h2, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, lt_of_lt_of_le h (min_le_left _ _), rfl⟩, ⟨i, lt_of_lt_of_le h (min_le_right _ _), rfl⟩⟩
  have hPriv_inter : ∀ n₁ n₂, Priv n₁ ∩ Priv n₂ = Priv (min n₁ n₂) := fun n₁ n₂ => by
    ext z; simp only [mem_inter, Priv, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j₁, h1, rfl⟩, ⟨j₂, h2, heq⟩⟩
      have hj : j₁ = j₂ := (Prod.mk.inj (Sum.inr.inj heq)).2.symm
      subst hj; exact ⟨j₁, lt_min h1 h2, rfl⟩
    · rintro ⟨j, h, rfl⟩
      exact ⟨⟨j, lt_of_lt_of_le h (min_le_left _ _), rfl⟩, ⟨j, lt_of_lt_of_le h (min_le_right _ _), rfl⟩⟩
  have himg_zero : ∀ m : Fin (L + 1), m.val = 0 → univ.image (univLabel hrem q m) = Va r := by
    intro m hm0; ext z
    simp only [mem_image, mem_univ, true_and, univLabel_zero hrem q m hm0, Va, mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := finShift_surj q.2.1 i
      change finShift q.2.1 j.val = i at hj
      exact ⟨j, j.isLt, by rw [hj]⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨finShift q.2.1 j.val, rfl⟩
  have himg_last : ∀ m : Fin (L + 1), m.val = L → univ.image (univLabel hrem q m) = Vb r := by
    intro m hmL; ext z
    simp only [mem_image, mem_univ, true_and, univLabel_last hL1 hrem q m hmL, Vb, mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := finShift_surj q.2.2 i
      change finShift q.2.2 j.val = i at hj
      exact ⟨j, j.isLt, by rw [hj]⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨finShift q.2.2 j.val, rfl⟩
  have himg_mid : ∀ m : Fin (L + 1), m.val ≠ 0 → m.val ≠ L →
      univ.image (univLabel hrem q m) =
        Va (min s ((L - m.val) * d)) ∪ Priv ((L - m.val) * d) ∪ Vb (r - (L - m.val) * d) := by
    intro m hm0 hmL
    have hmle : (L - m.val) * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
    have hmlt_r : (L - m.val) * d < r := by omega
    ext z
    simp only [mem_image, mem_univ, true_and, mem_union, Va, Priv, Vb, mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      rw [univLabel_mid hrem q m hm0 hmL]
      by_cases hlt : i.val < (L - m.val) * d
      · simp only [hlt, ↓reduceDIte]
        by_cases his : i.val < s
        · simp only [his, ↓reduceDIte]
          exact Or.inl (Or.inl ⟨i, lt_min his hlt, rfl⟩)
        · simp only [his, ↓reduceDIte]
          exact Or.inl (Or.inr ⟨⟨i.val - s, by omega⟩, by dsimp; omega, rfl⟩)
      · simp only [hlt, ↓reduceDIte]
        have hilt := i.isLt
        exact Or.inr ⟨⟨i.val - (L - m.val) * d, by omega⟩, by dsimp; omega, rfl⟩
    · rintro ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨i, hi, rfl⟩)
      · refine ⟨i, ?_⟩
        rw [univLabel_mid hrem q m hm0 hmL]
        have h1 : i.val < (L - m.val) * d := lt_of_lt_of_le hi (min_le_right _ _)
        have h2 : i.val < s := lt_of_lt_of_le hi (min_le_left _ _)
        simp [h1, h2]
      · refine ⟨⟨s + j.val, by omega⟩, ?_⟩
        rw [univLabel_mid hrem q m hm0 hmL]
        have h1 : s + j.val < (L - m.val) * d := hj
        have h2 : ¬ s + j.val < s := by omega
        simp only [h1, ↓reduceDIte, h2]
        congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · refine ⟨⟨i.val + (L - m.val) * d, by omega⟩, ?_⟩
        rw [univLabel_mid hrem q m hm0 hmL]
        have h1 : ¬ i.val + (L - m.val) * d < (L - m.val) * d := by omega
        have h2 : i.val + (L - m.val) * d - (L - m.val) * d = i.val := by omega
        simp [h1, h2]
  have htlt := t.isLt
  by_cases ht0 : t.val = 0
  · change ((univ.image (univLabel hrem q t.castSucc)) ∩ (univ.image (univLabel hrem q t.succ))).card = s
    rw [himg_zero t.castSucc (by simp [ht0]),
      himg_mid t.succ (by simp) (by simp [ht0]; omega)]
    have hrem1 : (L - t.succ.val) * d = s + Δ := by simp [Fin.val_succ, ht0, hrem]
    rw [hrem1, min_eq_left (by omega : s ≤ s + Δ)]
    have hinter : Va r ∩ (Va s ∪ Priv (s + Δ) ∪ Vb (r - (s + Δ))) = Va s := by
      ext z
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hz, (h1 | h2) | h3⟩
        · exact h1
        · exact (disjoint_left.mp (hdisj_Va_Priv r (s + Δ)) hz h2).elim
        · exact (disjoint_left.mp (hdisj_Va_Vb r (r - (s + Δ))) hz h3).elim
      · intro h1
        refine ⟨?_, Or.inl (Or.inl h1)⟩
        rcases mem_image.mp h1 with ⟨i, hi, rfl⟩
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩
    rw [hinter, hVa_card s (by omega)]
  · by_cases htL : t.val + 1 = L
    · change ((univ.image (univLabel hrem q t.castSucc)) ∩ (univ.image (univLabel hrem q t.succ))).card = s
      rw [himg_mid t.castSucc (by simp [ht0]) (by simp; omega),
        himg_last t.succ (by simp [htL])]
      have hremL : (L - t.castSucc.val) * d = d := by
        have : L - t.castSucc.val = 1 := by simp; omega
        rw [this, one_mul]
      rw [hremL]
      have hinter : (Va (min s d) ∪ Priv d ∪ Vb (r - d)) ∩ Vb r = Vb (r - d) := by
        ext z; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨(h1 | h2) | h3, hz⟩
          · exact (disjoint_left.mp (hdisj_Va_Vb _ r) h1 hz).elim
          · exact (disjoint_left.mp (hdisj_Priv_Vb _ r) h2 hz).elim
          · exact h3
        · intro h3
          refine ⟨Or.inr h3, ?_⟩
          rcases mem_image.mp h3 with ⟨i, _, rfl⟩
          exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩
      rw [hinter, hVb_card (r - d) (by omega)]
      omega
    · change ((univ.image (univLabel hrem q t.castSucc)) ∩ (univ.image (univLabel hrem q t.succ))).card = s
      rw [himg_mid t.castSucc (by simp [ht0]) (by simp; omega),
        himg_mid t.succ (by simp) (by simp; omega)]
      set r1 := (L - t.castSucc.val) * d
      set r2 := (L - t.succ.val) * d
      have hr_diff : r1 = r2 + d := by
        have hsub : L - t.castSucc.val = (L - t.succ.val) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega
        dsimp only [r1, r2]; rw [hsub, add_mul, one_mul]
      have hr1_le : r1 ≤ s + Δ := by
        dsimp only [r1]
        have : L - t.castSucc.val ≤ L - 1 := by simp; omega
        calc (L - t.castSucc.val) * d ≤ (L - 1) * d := Nat.mul_le_mul_right d this
          _ = s + Δ := hrem
      have hr1_lt : r1 < r := by omega
      have hinter : (Va (min s r1) ∪ Priv r1 ∪ Vb (r - r1)) ∩ (Va (min s r2) ∪ Priv r2 ∪ Vb (r - r2)) =
          Va (min s r2) ∪ Priv r2 ∪ Vb (r - r1) := by
        ext z; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨(h1 | h2) | h3, (k1 | k2) | k3⟩
          · exact Or.inl (Or.inl k1)
          · exact (disjoint_left.mp (hdisj_Va_Priv _ _) h1 k2).elim
          · exact (disjoint_left.mp (hdisj_Va_Vb _ _) h1 k3).elim
          · exact (disjoint_left.mp (hdisj_Va_Priv _ _) k1 h2).elim
          · exact Or.inl (Or.inr k2)
          · exact (disjoint_left.mp (hdisj_Priv_Vb _ _) h2 k3).elim
          · exact (disjoint_left.mp (hdisj_Va_Vb _ _) k1 h3).elim
          · exact (disjoint_left.mp (hdisj_Priv_Vb _ _) k2 h3).elim
          · exact Or.inr h3
        · rintro ((h1 | h2) | h3)
          · refine ⟨Or.inl (Or.inl ?_), Or.inl (Or.inl h1)⟩
            rcases mem_image.mp h1 with ⟨i, hi, rfl⟩
            have hi' := (mem_filter.mp hi).2
            exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
          · refine ⟨Or.inl (Or.inr ?_), Or.inl (Or.inr h2)⟩
            rcases mem_image.mp h2 with ⟨j, hj, rfl⟩
            have hj' := (mem_filter.mp hj).2
            exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
          · refine ⟨Or.inr h3, Or.inr ?_⟩
            rcases mem_image.mp h3 with ⟨i, hi, rfl⟩
            have hi' := (mem_filter.mp hi).2
            exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
      rw [hinter,
        card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_Va_Vb _ _, hdisj_Priv_Vb _ _⟩),
        card_union_of_disjoint (hdisj_Va_Priv _ _),
        hVa_card (min s r2) (by omega),
        hPriv_card r2 (by omega),
        hVb_card (r - r1) (by omega)]
      omega

/-- Canonical assignment `g*` on `G^path_{r, k, L}` using `univStepMatch` on every edge. -/
noncomputable def univCanonAssign {r k s d L Δ : ℕ} (hL : 1 ≤ L) (hrem : (L - 1) * d = s + Δ) :
    pathEdges r k L → Matching r := fun e =>
  let p := Classical.choose (mem_image.mp e.2)
  univStepMatch hL hrem p.1 p.2

theorem univCanonAssign_eq {r k s d L Δ : ℕ} (hL : 2 ≤ L) (hrem : (L - 1) * d = s + Δ)
    (q : BipQ r k) (t : Fin L) :
    univCanonAssign (by omega) hrem ⟨pathEdge q t, pathEdge_mem q t⟩ =
      univStepMatch (by omega) hrem q t := by
  unfold univCanonAssign
  have hp : Classical.choose (mem_image.mp (pathEdge_mem (r := r) (k := k) (L := L) q t)) = (q, t) :=
    pathEdge_inj hL (Classical.choose_spec (mem_image.mp (pathEdge_mem q t))).2
  rw [hp]

/-- Canonical assignment `g*` is valid (every edge has matching size `s`, hence `α_s = 1 ≠ 0`)
and realizes `(UnivW r k Δ, univAdj (r := r) (k := k) hrem)`. -/
theorem univ_canonical_realizes {r k s d L Δ : ℕ} {S : Finset ℕ}
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hL : 2 ≤ L) (hΔlt : Δ < d)
    (hrem : (L - 1) * d = s + Δ) (hsd : s + d = r)
    (hmin_mem : s ∈ S) (hmin : ∀ x ∈ S, s ≤ x) :
    ValidAssignment S (pathEdges r k L) (univCanonAssign (by omega) hrem) ∧
    RealizesGraph (pathEdges r k L) (univCanonAssign (by omega) hrem) (univAdj (r := r) (k := k) hrem) := by
  have hL1 : 1 ≤ L := by omega
  let g := univCanonAssign (r := r) (k := k) (s := s) (d := d) (L := L) (Δ := Δ) hL1 hrem
  have hval : ValidAssignment S (pathEdges r k L) g := by
    rintro ⟨e, he⟩
    rcases mem_image.mp he with ⟨⟨q, t⟩, _, rfl⟩
    change alpha S (univCanonAssign hL1 hrem ⟨pathEdge q t, pathEdge_mem q t⟩).size ≠ 0
    rw [univCanonAssign_eq hL hrem, univStepMatch_size hs hd hL hΔlt hrem hsd,
      alpha_min_eq_one hmin_mem hmin]
    decide
  have hstep_eq : ∀ x y, IdentStep (pathEdges r k L) g x y → univPi hrem x = univPi hrem y := by
    rintro ⟨wx, ix⟩ ⟨wy, iy⟩ ⟨⟨e, he⟩, ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩⟩
    · rcases mem_image.mp he with ⟨⟨q, t⟩, _, rfl⟩
      simp only at h1 h2; subst h1; subst h2
      change (ix, iy) ∈ (univCanonAssign hL1 hrem ⟨pathEdge q t, pathEdge_mem q t⟩).pairs at hm
      rw [univCanonAssign_eq hL hrem] at hm
      have hl := (mem_filter.mp hm).2
      change univPi hrem (pathNode q t.castSucc, ix) = univPi hrem (pathNode q t.succ, iy)
      rw [univPi_node hL1 hrem, univPi_node hL1 hrem, hl]
    · rcases mem_image.mp he with ⟨⟨q, t⟩, _, rfl⟩
      simp only at h1 h2; subst h1; subst h2
      change (iy, ix) ∈ (univCanonAssign hL1 hrem ⟨pathEdge q t, pathEdge_mem q t⟩).pairs at hm
      rw [univCanonAssign_eq hL hrem] at hm
      have hl := (mem_filter.mp hm).2
      change univPi hrem (pathNode q t.succ, ix) = univPi hrem (pathNode q t.castSucc, iy)
      rw [univPi_node hL1 hrem, univPi_node hL1 hrem, hl.symm]
  -- Canonical representative `rep w` in `PathV r k L × Fin r` for every `w : UnivW r k Δ`:
  -- Core vertex `(a, i)` -> `(Sum.inl a, i)`
  -- Private vertex `(q, j)` -> `(Sum.inr (q, ⟨0, _⟩), ⟨s + j.val, _⟩)` (i.e. step 1 of path `q`!)
  let rep : UnivW r k Δ → PathV r k L × Fin r := fun w =>
    match w with
    | Sum.inl (a, i) => (Sum.inl a, i)
    | Sum.inr (q, j) => (Sum.inr (q, ⟨0, by omega⟩), ⟨s + j.val, by have := j.isLt; omega⟩)
  have hpi_rep : ∀ w : UnivW r k Δ, univPi hrem (rep w) = w := by
    rintro (⟨a, i⟩ | ⟨q, j⟩)
    · rfl
    · have hjlt := j.isLt
      change univLabel hrem q ⟨1, by omega⟩ ⟨s + j.val, by omega⟩ = Sum.inr (q, j)
      rw [univLabel_mid hrem q _ (by dsimp; omega) (by dsimp; omega)]
      have hlt : s + j.val < (L - 1) * d := by omega
      have hns : ¬ s + j.val < s := by omega
      simp only [hlt, ↓reduceDIte, hns]
      congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  have hto_rep : ∀ (q : BipQ r k) (t : Fin (L + 1)) (i : Fin r),
      IdentRel (pathEdges r k L) g (pathNode q t, i) (rep (univLabel hrem q t i)) := by
    intro q t i
    have hstep_edge : ∀ (m : Fin L) (i₁ i₂ : Fin r),
        univLabel hrem q m.castSucc i₁ = univLabel hrem q m.succ i₂ →
        IdentRel (pathEdges r k L) g (pathNode q m.castSucc, i₁) (pathNode q m.succ, i₂) := by
      intro m i₁ i₂ hl
      refine Relation.EqvGen.rel _ _ ⟨⟨pathEdge q m, pathEdge_mem q m⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩
      simp only [g, univCanonAssign_eq hL hrem, univStepMatch, mem_filter, mem_univ, true_and]
      exact hl
    by_cases h0 : t.val = 0
    · rw [pathNode_zero q t h0, univLabel_zero hrem q t h0]
      exact Relation.EqvGen.refl _
    · by_cases htL : t.val = L
      · rw [pathNode_last hL1 q t htL, univLabel_last hL1 hrem q t htL]
        exact Relation.EqvGen.refl _
      · by_cases hlt : i.val < (L - t.val) * d
        · -- Non-Vb vertex: walk DOWN from step `t` to step `1` (or step `0` if `i.val < s`)!
          have hdown1 : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmL : m < L), i.val < (L - m) * d →
              IdentRel (pathEdges r k L) g (pathNode q ⟨m, by omega⟩, i)
                (pathNode q ⟨1, by omega⟩, i) := by
            intro m
            induction m with
            | zero => intro hm1; omega
            | succ p ih =>
              intro _ hpL hpi
              by_cases hp0 : p = 0
              · subst hp0; exact Relation.EqvGen.refl _
              · have hpi_prev : i.val < (L - p) * d := by
                  have : (L - (p + 1)) * d ≤ (L - p) * d := Nat.mul_le_mul_right d (by omega)
                  omega
                have hstep_p := hstep_edge ⟨p, by omega⟩ i i (by
                  rw [univLabel_mid hrem q _ (by simp [hp0]) (by simp; omega),
                    univLabel_mid hrem q _ (by simp) (by simp; omega)]
                  simp only [Fin.val_castSucc, Fin.val_succ, hpi_prev, hpi, ↓reduceDIte])
                exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hstep_p)
                  (ih (by omega) (by omega) hpi_prev)
          have htlt := t.isLt
          have hto1 := hdown1 t.val (by omega) (by omega) hlt
          by_cases his : i.val < s
          · have hlab : univLabel hrem q t i = Sum.inl (q.1.1.1, finShift q.2.1 i.val) := by
              rw [univLabel_mid hrem q t h0 htL]; simp [hlt, his]
            rw [hlab]
            have hstep0 := hstep_edge ⟨0, by omega⟩ (finShift q.2.1 i.val) i (by
              rw [univLabel_zero hrem q _ rfl,
                univLabel_mid hrem q _ (by simp) (by simp; omega)]
              have h1lt : i.val < (L - 1) * d := by omega
              simp only [Fin.val_succ, zero_add, h1lt, his, ↓reduceDIte])
            rw [pathNode_zero q _ rfl] at hstep0
            exact Relation.EqvGen.trans _ _ _ hto1 (Relation.EqvGen.symm _ _ hstep0)
          · have hlt1 : i.val < (L - 1) * d := by
              have : (L - t.val) * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
              omega
            have hlab : univLabel hrem q t i = Sum.inr (q, ⟨i.val - s, by omega⟩) := by
              rw [univLabel_mid hrem q t h0 htL]; simp [hlt, his]
            rw [hlab]
            have hnode1 : pathNode (L := L) q ⟨1, by omega⟩ = Sum.inr (q, ⟨0, by omega⟩) := by
              rw [pathNode_mid q _ (by dsimp; omega) (by dsimp; omega)]
              rfl
            have hi_eq : (⟨s + (i.val - s), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
            dsimp only [rep]
            rw [← hnode1, hi_eq]
            exact hto1
        · -- Vb vertex: walk UP from step `t` to step `L`!
          have htlt := t.isLt
          set m := i.val - (L - t.val) * d
          have hlt_r : (L - t.val) * d < r := by
            have : (L - t.val) * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
            omega
          have hm_lt : m < r - (L - t.val) * d := by have := i.isLt; omega
          have hlab : univLabel hrem q t i = Sum.inl (q.1.1.2, finShift q.2.2 m) := by
            rw [univLabel_mid hrem q t h0 htL]; simp [hlt, m]
          rw [hlab]
          have hup : ∀ (rem : ℕ) (p : ℕ) (hpr : p + rem = L) (hp1 : 1 ≤ p) (hpL : p < L)
              (hmlt : m < r - (L - p) * d),
              IdentRel (pathEdges r k L) g
                (pathNode q ⟨p, by omega⟩, ⟨m + (L - p) * d, by
                  have : (L - p) * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
                  omega⟩)
                (Sum.inl q.1.1.2, finShift q.2.2 m) := by
            intro rem
            induction rem with
            | zero => intro p hpr _ hpL; omega
            | succ rem ih =>
              intro p hpr hp1 hpL hmlt
              have hple : (L - p) * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
              let i_p : Fin r := ⟨m + (L - p) * d, by omega⟩
              have hlab_p : univLabel (L := L) hrem q ⟨p, by omega⟩ i_p =
                  Sum.inl (q.1.1.2, finShift q.2.2 m) := by
                rw [univLabel_mid hrem q _ (by dsimp; omega) (by dsimp; omega)]
                have hnlt : ¬ i_p.val < (L - p) * d := by simp [i_p]
                have hsub : i_p.val - (L - p) * d = m := by simp [i_p]
                simp [hnlt, hsub]
              by_cases hrem0 : rem = 0
              · subst hrem0
                have hp1L : p + 1 = L := by omega
                have hstep_end := hstep_edge ⟨p, by omega⟩ i_p (finShift q.2.2 m) (by
                  have h1 : (⟨p, by omega⟩ : Fin L).castSucc = ⟨p, by omega⟩ := rfl
                  have h2 : (⟨p, by omega⟩ : Fin L).succ = ⟨L, by omega⟩ := Fin.ext (by simp [hp1L])
                  rw [h1, h2, hlab_p, univLabel_last hL1 hrem q _ rfl])
                have hnodeL : pathNode q (⟨p, by omega⟩ : Fin L).succ = Sum.inl q.1.1.2 :=
                  pathNode_last hL1 q _ (by simp [hp1L])
                rw [hnodeL] at hstep_end
                exact hstep_end
              · have hp1le : (L - (p + 1)) * d ≤ (L - p) * d := Nat.mul_le_mul_right d (by omega)
                have hmlt1 : m < r - (L - (p + 1)) * d := by omega
                let i_next : Fin r := ⟨m + (L - (p + 1)) * d, by omega⟩
                have hlab_next : univLabel (L := L) hrem q ⟨p + 1, by omega⟩ i_next =
                    Sum.inl (q.1.1.2, finShift q.2.2 m) := by
                  rw [univLabel_mid hrem q _ (by dsimp; omega) (by dsimp; omega)]
                  have hnlt : ¬ i_next.val < (L - (p + 1)) * d := by simp [i_next]
                  have hsub : i_next.val - (L - (p + 1)) * d = m := by simp [i_next]
                  simp [hnlt, hsub]
                have hstep_mid := hstep_edge ⟨p, by omega⟩ i_p i_next (hlab_p.trans hlab_next.symm)
                exact Relation.EqvGen.trans _ _ _ hstep_mid
                  (ih (p + 1) (by omega) (by omega) (by omega) hmlt1)
          have hi_eq : i = ⟨m + (L - t.val) * d, by omega⟩ := Fin.ext (by simp [m]; omega)
          have hres := hup (L - t.val) t.val (by omega) (by omega) (by omega) hm_lt
          simpa [← hi_eq] using hres
  have hreal : RealizesGraph (pathEdges r k L) g (univAdj (r := r) (k := k) hrem) := by
    refine ⟨univPi hrem, ?_, ?_, ?_, fun _ _ => Iff.rfl⟩
    · intro x y
      have hrel_eq : ∀ u v, IdentRel (pathEdges r k L) g u v → univPi hrem u = univPi hrem v := by
        intro u v hr
        induction hr with
        | rel u v hs' => exact hstep_eq u v hs'
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hto_any : ∀ z : PathV r k L × Fin r,
          IdentRel (pathEdges r k L) g z (rep (univPi hrem z)) := by
        rintro ⟨a | ⟨q, j⟩, i⟩
        · exact Relation.EqvGen.refl _
        · have hjlt := j.isLt
          have hnode : pathNode (L := L) q ⟨j.val + 1, by omega⟩ = Sum.inr (q, j) := by
            rw [pathNode_mid q _ (by dsimp; omega) (by dsimp; omega)]
            exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp)))
          have h := hto_rep q ⟨j.val + 1, by omega⟩ i
          rw [hnode] at h
          exact h
      constructor
      · intro hxy
        have hrx := hto_any x
        have hry := hto_any y
        rw [hxy] at hrx
        exact Relation.EqvGen.trans _ _ _ hrx (Relation.EqvGen.symm _ _ hry)
      · exact hrel_eq x y
    · intro u
      exact ⟨rep u, hpi_rep u⟩
    · intro w i j hij
      rcases w with a | ⟨q, m⟩
      · exact (Prod.mk.inj (Sum.inl.inj hij)).2
      · have hmlt := m.isLt
        change univLabel (L := L) hrem q ⟨m.val + 1, by omega⟩ i =
          univLabel (L := L) hrem q ⟨m.val + 1, by omega⟩ j at hij
        exact univLabel_inj hL1 hrem q ⟨m.val + 1, by omega⟩ hij
  exact ⟨hval, hreal⟩

/-- Step 1 of Universal Theorem: In ANY valid assignment `g` realizing `γ*` (with every
edge matching size `≥ s = r - d`), the `k + 1` root blocks `B_r(P_0), ..., B_r(P_k)` map
bijectively onto the core clique `Sum.inl '' univ` of size `r * (k + 1)`. -/
theorem univ_parts_bijective {r k s d L Δ : ℕ}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hL : 2 ≤ L) (hd : 1 ≤ d) (hΔlt : Δ < d)
    (hrem : (L - 1) * d = s + Δ) (hsd : s + d = r)
    {g : pathEdges r k L → Matching r}
    (hminM : ∀ e : pathEdges r k L, s ≤ (g e).size)
    {π : PathV r k L × Fin r → UnivW r k Δ}
    (hfib : ∀ x y, π x = π y ↔ IdentRel (pathEdges r k L) g x y)
    (hsurj : ∀ u : UnivW r k Δ, ∃ x, π x = u)
    (hinj : ∀ (w : PathV r k L) (i j : Fin r), π (w, i) = π (w, j) → i = j)
    (hadj : ∀ u v : UnivW r k Δ, univAdj (r := r) (k := k) hrem u v ↔ QuotientGraphAdj π u v) :
    (∀ p : Fin (k + 1) × Fin r, ∃ u : Fin (k + 1) × Fin r, π (Sum.inl p.1, p.2) = Sum.inl u) ∧
    Function.Injective (fun p : Fin (k + 1) × Fin r => π (Sum.inl p.1, p.2)) := by
  have hcover_core : ∀ u : Fin (k + 1) × Fin r, ∃ p : Fin (k + 1) × Fin r,
      π (Sum.inl p.1, p.2) = Sum.inl u := by
    intro u
    by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := hsurj (Sum.inl u)
    rcases x with ⟨a | ⟨q, j₀⟩, i₀⟩
    · exact hno (a, i₀) hx
    · have hnot_inl : ∀ (w : PathV r k L) (i : Fin r), π (w, i) = Sum.inl u → ∀ c, w ≠ Sum.inl c := by
        intro w i hwi c hc; subst hc; exact hno (c, i) hwi
      have hnode_inr : ∀ (q' : BipQ r k) (t : Fin (L + 1)) (i : Fin r),
          π (pathNode q' t, i) = Sum.inl u → ∃ j : Fin (L - 1), pathNode q' t = Sum.inr (q', j) := by
        intro q' t i hti
        by_cases h0 : t.val = 0
        · exact (hnot_inl _ i hti q'.1.1.1 (pathNode_zero q' t h0)).elim
        · by_cases hL' : t.val = L
          · exact (hnot_inl _ i hti q'.1.1.2 (pathNode_last (by omega) q' t hL')).elim
          · exact ⟨⟨t.val - 1, by omega⟩, pathNode_mid q' t h0 hL'⟩
      have hstep_same : ∀ a b, IdentStep (pathEdges r k L) g a b →
          π a = Sum.inl u → ((∃ j, a.1 = Sum.inr (q, j)) ↔ (∃ j, b.1 = Sum.inr (q, j))) := by
        intro a b hab hau
        have hbu : π b = Sum.inl u := ((hfib a b).mpr (Relation.EqvGen.rel _ _ hab)).symm.trans hau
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
          π a = Sum.inl u → ((∃ j, a.1 = Sum.inr (q, j)) ↔ (∃ j, b.1 = Sum.inr (q, j))) := by
        intro a b hab
        induction hab with
        | rel a b hs' => intro hau; exact hstep_same a b hs' hau
        | refl _ => intro _; exact Iff.rfl
        | symm a b hab' ih =>
          intro hbu
          have hau : π a = Sum.inl u := ((hfib a b).mpr hab').trans hbu
          exact (ih hau).symm
        | trans a b c hab' hbc' ih1 ih2 =>
          intro hau
          have hbu : π b = Sum.inl u := ((hfib a b).mpr hab').symm.trans hau
          exact (ih1 hau).trans (ih2 hbu)
      have hstay : ∀ y, IdentRel (pathEdges r k L) g (Sum.inr (q, j₀), i₀) y →
          ∃ j : Fin (L - 1), y.1 = Sum.inr (q, j) := fun y hy =>
        (hsym _ _ hy hx).mp ⟨j₀, rfl⟩
      let blk (j : Fin (L - 1)) : Finset (UnivW r k Δ) :=
        univ.image (fun i : Fin r => π (Sum.inr (q, j), i))
      let Uq : Finset (UnivW r k Δ) := (univ : Finset (Fin (L - 1))).biUnion blk
      have hall_core : (univ : Finset (Fin (k + 1) × Fin r)).image Sum.inl ⊆ Uq := by
        intro z hz
        rcases mem_image.mp hz with ⟨v, _, rfl⟩
        by_cases hvu : v = u
        · subst hvu
          exact mem_biUnion.mpr ⟨j₀, mem_univ _, mem_image.mpr ⟨i₀, mem_univ _, hx⟩⟩
        · have huv : univAdj (r := r) (k := k) hrem (Sum.inl u) (Sum.inl v) :=
            univAdj_core_clique hs hL hΔlt hrem hsd u v (Ne.symm hvu)
          obtain ⟨_, w, i, j, hwi, hwj⟩ := (hadj _ _).mp huv
          have hrel := (hfib _ _).mp (hx.trans hwi.symm)
          obtain ⟨jm, hjm⟩ := hstay (w, i) hrel
          simp only at hjm; subst hjm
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
            have hsd' := (step_sdiff_card_le hfib hinj (e := ⟨pathEdge q ei, pathEdge_mem q ei⟩)).2
            have hge := hminM ⟨pathEdge q ei, pathEdge_mem q ei⟩
            change ((univ.image fun j : Fin r => π (pathNode q ei.succ, j)) \
              (univ.image fun i : Fin r => π (pathNode q ei.castSucc, i))).card ≤
              r - (g ⟨pathEdge q ei, pathEdge_mem q ei⟩).size at hsd'
            rw [he1, he2] at hsd'
            exact hsd'.trans (by omega)
          have hsub_diff : blk ⟨m + 1, hm⟩ \ (Sprev.biUnion blk) ⊆ blk ⟨m + 1, hm⟩ \ blk ⟨m, by omega⟩ := by
            intro v hv
            obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
            refine mem_sdiff.mpr ⟨hv1, fun hbm => hv2 ?_⟩
            exact mem_biUnion.mpr ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, le_rfl⟩, hbm⟩
          have hunion_le : ((Sprev.biUnion blk) ∪ blk ⟨m + 1, hm⟩).card ≤
              (Sprev.biUnion blk).card + (blk ⟨m + 1, hm⟩ \ (Sprev.biUnion blk)).card := by
            rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
          rw [hsplit]
          calc ((Sprev.biUnion blk) ∪ blk ⟨m + 1, hm⟩).card
              ≤ (Sprev.biUnion blk).card + (blk ⟨m + 1, hm⟩ \ (Sprev.biUnion blk)).card := hunion_le
            _ ≤ (r + m * d) + d := Nat.add_le_add (ih (by omega)) ((card_le_card hsub_diff).trans hstep_d)
            _ = r + (m + 1) * d := by ring
      have hUq_eq : Uq = (univ.filter fun j : Fin (L - 1) => j.val ≤ L - 2).biUnion blk := by
        dsimp only [Uq]; congr 1; ext j
        have hj := j.isLt
        simp only [mem_univ, mem_filter, true_and, true_iff]; omega
      have hUq_le : Uq.card ≤ r + (L - 2) * d := by
        rw [hUq_eq]; exact hprefix (L - 2) (by omega)
      have hcard := (card_le_card hall_core).trans hUq_le
      rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin] at hcard
      have hL2 : (L - 2) * d + d = (L - 1) * d := by
        have : L - 2 + 1 = L - 1 := by omega
        calc (L - 2) * d + d = (L - 2 + 1) * d := by ring
          _ = (L - 1) * d := by rw [this]
      nlinarith
  -- Pigeonhole: image of `Fin (k + 1) × Fin r` contains `univ.image Sum.inl` of the exact same card!
  let Core : Finset (UnivW r k Δ) := (univ : Finset (Fin (k + 1) × Fin r)).image Sum.inl
  let f : Fin (k + 1) × Fin r → UnivW r k Δ := fun p => π (Sum.inl p.1, p.2)
  have hsub : Core ⊆ univ.image f := by
    intro z hz
    rcases mem_image.mp hz with ⟨u, _, rfl⟩
    obtain ⟨p, hp⟩ := hcover_core u
    exact mem_image.mpr ⟨p, mem_univ _, hp⟩
  have hCore_card : Core.card = (univ : Finset (Fin (k + 1) × Fin r)).card := by
    rw [card_image_of_injective _ Sum.inl_injective]
  have heq_img : univ.image f = Core := by
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [hCore_card]; exact card_image_le
  have hcard_eq : (univ.image f).card = (univ : Finset (Fin (k + 1) × Fin r)).card := by
    rw [heq_img, hCore_card]
  have hinj_f : Function.Injective f := by
    have hinjOn := (card_image_iff (s := (univ : Finset (Fin (k + 1) × Fin r))) (f := f)).mp hcard_eq
    intro a b hab
    exact hinjOn (mem_univ a) (mem_univ b) hab
  refine ⟨fun p => ?_, hinj_f⟩
  have hmem : f p ∈ Core := heq_img ▸ mem_image_of_mem f (mem_univ p)
  rcases mem_image.mp hmem with ⟨u, _, hu⟩
  exact ⟨u, hu.symm⟩

/-- Step 2 of Universal Theorem (the 5-line Finset counting argument!):
In ANY valid assignment `g` realizing `γ*` (with every edge matching size `≥ s`),
EVERY edge `e ∈ pathEdges r k L` has matching size EXACTLY `s`! -/
theorem univ_all_edges_exact_s {r k s d L Δ : ℕ}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hL : 2 ≤ L) (hd : 1 ≤ d) (hΔlt : Δ < d)
    (hrem : (L - 1) * d = s + Δ) (hsd : s + d = r)
    {g : pathEdges r k L → Matching r}
    (hminM : ∀ e : pathEdges r k L, s ≤ (g e).size)
    (hreal : RealizesGraph (pathEdges r k L) g (univAdj (r := r) (k := k) hrem))
    (e : pathEdges r k L) :
    (g e).size = s := by
  obtain ⟨π, hfib, hsurj, hinj, hadj⟩ := hreal
  obtain ⟨hroot_core, hroot_inj⟩ := univ_parts_bijective hs hk hL hd hΔlt hrem hsd hminM hfib hsurj hinj hadj
  let Core : Finset (UnivW r k Δ) := (univ : Finset (Fin (k + 1) × Fin r)).image Sum.inl
  let A (q : BipQ r k) (t : Fin (L + 1)) : Finset (UnivW r k Δ) :=
    univ.image (fun i : Fin r => π (pathNode q t, i))
  let Spath (q : BipQ r k) (m : ℕ) : Finset (UnivW r k Δ) :=
    (univ.filter fun t : Fin (L + 1) => t.val ≤ m).biUnion (A q)
  have hS_bound : ∀ (q : BipQ r k) (m : ℕ) (hm : m ≤ L),
      (Spath q m).card ≤ r +
        ∑ i ∈ univ.filter (fun i : Fin L => i.val < m), (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size) := by
    intro q m
    induction m with
    | zero =>
      intro _
      have hf : (univ.filter fun t : Fin (L + 1) => t.val ≤ 0) = {⟨0, by omega⟩} := by
        ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
      have hempty : (univ.filter fun i : Fin L => i.val < 0) = ∅ := by ext i; simp
      dsimp only [Spath]
      rw [hf, singleton_biUnion, hempty, sum_empty, add_zero]
      calc (A q ⟨0, by omega⟩).card ≤ (univ : Finset (Fin r)).card := card_image_le
        _ = r := by simp
    | succ m ih =>
      intro hm
      have hsplit : Spath q (m + 1) = Spath q m ∪ A q ⟨m + 1, by omega⟩ := by
        ext v; dsimp only [Spath]
        simp only [mem_biUnion, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨t, htle, hv⟩
          by_cases ht : t.val ≤ m
          · exact Or.inl ⟨t, ht, hv⟩
          · have hteq : t = ⟨m + 1, by omega⟩ := Fin.ext (show t.val = m + 1 by omega)
            rw [hteq] at hv
            exact Or.inr hv
        · rintro (⟨t, htle, hv⟩ | hv)
          · exact ⟨t, by omega, hv⟩
          · exact ⟨⟨m + 1, by omega⟩, le_rfl, hv⟩
      let ei : Fin L := ⟨m, by omega⟩
      have hsub_diff : A q ⟨m + 1, by omega⟩ \ Spath q m ⊆ A q ei.succ \ A q ei.castSucc := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
        refine mem_sdiff.mpr ⟨hv1, fun hbm => hv2 ?_⟩
        exact mem_biUnion.mpr ⟨ei.castSucc, mem_filter.mpr ⟨mem_univ _, by simp [ei]⟩, hbm⟩
      have hstep_sd := (step_sdiff_card_le hfib hinj (e := ⟨pathEdge q ei, pathEdge_mem q ei⟩)).2
      have hunion_le : (Spath q m ∪ A q ⟨m + 1, by omega⟩).card ≤
          (Spath q m).card + (A q ⟨m + 1, by omega⟩ \ Spath q m).card := by
        rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
      have hfilt : (univ.filter fun i : Fin L => i.val < m + 1) =
          insert ei (univ.filter fun i : Fin L => i.val < m) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, ei]; omega
      have hnotmem : ei ∉ univ.filter (fun i : Fin L => i.val < m) := by simp [ei]
      rw [hsplit, hfilt, sum_insert hnotmem]
      have hih := ih (by omega)
      have hdiff : (A q ⟨m + 1, by omega⟩ \ Spath q m).card ≤ r - (g ⟨pathEdge q ei, pathEdge_mem q ei⟩).size :=
        (card_le_card hsub_diff).trans hstep_sd
      omega
  have hq_priv : ∀ q : BipQ r k,
      (Spath q L \ Core).card + r ≤ ∑ i : Fin L, (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size) := by
    intro q
    have hSL := hS_bound q L le_rfl
    have hfiltL : (univ.filter fun i : Fin L => i.val < L) = univ := by ext i; simp
    rw [hfiltL] at hSL
    let EndQ := A q ⟨0, by omega⟩ ∪ A q ⟨L, by omega⟩
    have hEnd_sub_S : EndQ ⊆ Spath q L := by
      intro v hv
      rcases mem_union.mp hv with h0 | hL'
      · exact mem_biUnion.mpr ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, by omega⟩, h0⟩
      · exact mem_biUnion.mpr ⟨⟨L, by omega⟩, mem_filter.mpr ⟨mem_univ _, le_rfl⟩, hL'⟩
    have hEnd_sub_Core : EndQ ⊆ Core := by
      intro v hv
      rcases mem_union.mp hv with h0 | hL'
      · rcases mem_image.mp h0 with ⟨i, _, rfl⟩
        rw [pathNode_zero q _ rfl]
        obtain ⟨u, hu⟩ := hroot_core (q.1.1.1, i)
        rw [hu]; exact mem_image_of_mem _ (mem_univ u)
      · rcases mem_image.mp hL' with ⟨i, _, rfl⟩
        rw [pathNode_last (by omega) q _ rfl]
        obtain ⟨u, hu⟩ := hroot_core (q.1.1.2, i)
        rw [hu]; exact mem_image_of_mem _ (mem_univ u)
    have hdisj : Disjoint (A q ⟨0, by omega⟩) (A q ⟨L, by omega⟩) := by
      refine disjoint_left.mpr fun v h0 hL' => ?_
      rcases mem_image.mp h0 with ⟨i₁, _, rfl⟩
      rcases mem_image.mp hL' with ⟨i₂, _, h2⟩
      rw [pathNode_last (by omega) q ⟨L, by omega⟩ rfl, pathNode_zero q ⟨0, by omega⟩ rfl] at h2
      have hpeq := @hroot_inj (q.1.1.2, i₂) (q.1.1.1, i₁) h2
      exact ne_of_lt q.1.2 (Prod.mk.inj hpeq).1.symm
    have hA0_card : (A q ⟨0, by omega⟩).card = r := by
      rw [card_image_of_injOn (fun i _ j _ h => hinj _ i j h)]; simp
    have hAL_card : (A q ⟨L, by omega⟩).card = r := by
      rw [card_image_of_injOn (fun i _ j _ h => hinj _ i j h)]; simp
    have hEnd_card : EndQ.card = 2 * r := by
      rw [card_union_of_disjoint hdisj, hA0_card, hAL_card]; omega
    have hdisj_sdiff : Disjoint (Spath q L \ Core) EndQ :=
      disjoint_left.mpr fun v hv1 hv2 => (mem_sdiff.mp hv1).2 (hEnd_sub_Core hv2)
    have hunion_sub : (Spath q L \ Core) ∪ EndQ ⊆ Spath q L :=
      union_subset sdiff_subset hEnd_sub_S
    have hcard_le := card_le_card hunion_sub
    rw [card_union_of_disjoint hdisj_sdiff, hEnd_card] at hcard_le
    omega
  -- Every non-core vertex in `UnivW r k Δ` belongs to `Spath q L \ Core` for some `q : BipQ r k`:
  have hcover_priv : (univ : Finset (UnivW r k Δ)) \ Core ⊆
      (univ : Finset (BipQ r k)).biUnion (fun q => Spath q L \ Core) := by
    intro v hv
    obtain ⟨_, hv_nc⟩ := mem_sdiff.mp hv
    obtain ⟨⟨w, i⟩, hwi⟩ := hsurj v
    rcases w with a | ⟨q, j⟩
    · obtain ⟨u, hu⟩ := hroot_core (a, i)
      exact (hv_nc (hwi ▸ hu ▸ mem_image_of_mem _ (mem_univ u))).elim
    · refine mem_biUnion.mpr ⟨q, mem_univ _, mem_sdiff.mpr ⟨?_, hv_nc⟩⟩
      have hjlt := j.isLt
      have hnode : pathNode (L := L) q ⟨j.val + 1, by omega⟩ = Sum.inr (q, j) := by
        rw [pathNode_mid q _ (by dsimp; omega) (by dsimp; omega)]
        exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp)))
      refine mem_biUnion.mpr ⟨⟨j.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, ?_⟩
      exact mem_image.mpr ⟨i, mem_univ _, by rw [hnode, hwi]⟩
  have hpriv_eq : (univ : Finset (UnivW r k Δ)) \ Core =
      (univ : Finset (BipQ r k × Fin Δ)).image Sum.inr := by
    ext v
    rcases v with u | p
    · simp [Core]
    · simp [Core]
  have hpriv_card : ((univ : Finset (UnivW r k Δ)) \ Core).card = Fintype.card (BipQ r k) * Δ := by
    rw [hpriv_eq, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsum_priv : Fintype.card (BipQ r k) * Δ ≤ ∑ q : BipQ r k, (Spath q L \ Core).card := by
    rw [← hpriv_card]
    exact (card_le_card hcover_priv).trans card_biUnion_le
  have hLd_eq : L * d = Δ + r := by
    have : L * d = (L - 1) * d + d := by
      have h1 : L = (L - 1) + 1 := by omega
      conv_lhs => rw [h1]
      ring
    omega
  have hsum_ge : Fintype.card (BipQ r k) * (L * d) ≤
      ∑ q : BipQ r k, ∑ i : Fin L, (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size) := by
    calc Fintype.card (BipQ r k) * (L * d)
        = Fintype.card (BipQ r k) * Δ + Fintype.card (BipQ r k) * r := by rw [hLd_eq, mul_add]
      _ ≤ (∑ q : BipQ r k, (Spath q L \ Core).card) + ∑ _q : BipQ r k, r := by
          have : (∑ _q : BipQ r k, r) = Fintype.card (BipQ r k) * r := by simp
          omega
      _ = ∑ q : BipQ r k, ((Spath q L \ Core).card + r) := by rw [sum_add_distrib]
      _ ≤ ∑ q : BipQ r k, ∑ i : Fin L, (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size) :=
          sum_le_sum fun q _ => hq_priv q
  have hterm_le : ∀ (q : BipQ r k) (i : Fin L),
      r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size ≤ d := fun q i => by
    have := hminM ⟨pathEdge q i, pathEdge_mem q i⟩; omega
  have hsum_le : (∑ q : BipQ r k, ∑ i : Fin L, (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size)) ≤
      ∑ _q : BipQ r k, ∑ _i : Fin L, d :=
    sum_le_sum fun q _ => sum_le_sum fun i _ => hterm_le q i
  have hsum_d : (∑ _q : BipQ r k, ∑ _i : Fin L, d) = Fintype.card (BipQ r k) * (L * d) := by simp
  have hsum_eq : (∑ q : BipQ r k, ∑ i : Fin L, (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size)) =
      ∑ _q : BipQ r k, ∑ _i : Fin L, d :=
    le_antisymm hsum_le (hsum_d.symm ▸ hsum_ge)
  rcases mem_image.mp e.2 with ⟨⟨q₀, i₀⟩, _, heq⟩
  have he_eq : e = ⟨pathEdge q₀ i₀, pathEdge_mem q₀ i₀⟩ := Subtype.ext heq.symm
  rw [he_eq]
  have hall_eq : r - (g ⟨pathEdge q₀ i₀, pathEdge_mem q₀ i₀⟩).size = d := by
    by_contra hne
    have hlt : r - (g ⟨pathEdge q₀ i₀, pathEdge_mem q₀ i₀⟩).size < d :=
      lt_of_le_of_ne (hterm_le q₀ i₀) hne
    have hinner_lt : (∑ i : Fin L, (r - (g ⟨pathEdge q₀ i, pathEdge_mem q₀ i⟩).size)) < ∑ _i : Fin L, d :=
      sum_lt_sum (fun i _ => hterm_le q₀ i) ⟨i₀, mem_univ _, hlt⟩
    have houter_lt : (∑ q : BipQ r k, ∑ i : Fin L, (r - (g ⟨pathEdge q i, pathEdge_mem q i⟩).size)) <
        ∑ _q : BipQ r k, ∑ _i : Fin L, d :=
      sum_lt_sum (fun q _ => sum_le_sum fun i _ => hterm_le q i) ⟨q₀, mem_univ _, hinner_lt⟩
    exact ne_of_lt houter_lt hsum_eq
  have hle_r := (g ⟨pathEdge q₀ i₀, pathEdge_mem q₀ i₀⟩).size_le
  omega

/-- **Main Universal Theorem (`universal_beta_nonzero`)**:
For EVERY `r ≥ 2`, EVERY `k ≥ 2`, and EVERY nonempty `S ⊆ {1, ..., r - 1}` — with ZERO
sign condition and ZERO divisibility condition! — setting `s = min S`, `d = r - s`,
`L = ⌈r / d⌉ = (r + d - 1) / d`, `Δ = L * d - r`:
1. `G^path_{r, k, L}` has a rooted tree decomposition of width at most `k`;
2. The target simple loopless graph `γ* = (UnivW r k Δ, univAdj)` contains `K_{r*(k+1)}`
   as a subgraph on its core vertices (hence `tw(γ*) ≥ r*k + r - 1`);
3. A canonical valid realizing assignment `g*` exists;
4. EVERY valid realizing assignment `g` of `γ*` has `AssignWeight = +1`;
5. Consequently `β_{r,S}(G^path_{r,k,L}, γ*) ≥ 1 > 0`! -/
theorem universal_beta_nonzero {r k s : ℕ} {S : Finset ℕ}
    (hk : 2 ≤ k) (hs1 : 1 ≤ s) (hsr : s < r)
    (hmin_mem : s ∈ S) (hmin : ∀ x ∈ S, s ≤ x) :
    let d := r - s
    let L := (r + d - 1) / d
    let Δ := L * d - r
    ∃ (hrem : (L - 1) * d = s + Δ),
      (∃ D : RootedTreeDecomp (pathAdj r k L) (Unit ⊕ (BipQ r k × Fin (L - 1))),
        ∀ t, (D.bag t).card ≤ k + 1) ∧
      (∀ u, ¬ univAdj (r := r) (k := k) hrem u u) ∧
      (∀ u v, univAdj (r := r) (k := k) hrem u v → univAdj (r := r) (k := k) hrem v u) ∧
      (∀ x y : Fin (k + 1) × Fin r, x ≠ y → univAdj (r := r) (k := k) hrem (Sum.inl x) (Sum.inl y)) ∧
      ∃ gstar : pathEdges r k L → Matching r,
        ValidAssignment S (pathEdges r k L) gstar ∧
        RealizesGraph (pathEdges r k L) gstar (univAdj (r := r) (k := k) hrem) ∧
        (∀ g : pathEdges r k L → Matching r,
          ValidAssignment S (pathEdges r k L) g →
          RealizesGraph (pathEdges r k L) g (univAdj (r := r) (k := k) hrem) →
          AssignWeight S (pathEdges r k L) g = 1) ∧
        ∀ (F : Finset (pathEdges r k L → Matching r)),
          gstar ∈ F →
          (∀ g ∈ F, ValidAssignment S (pathEdges r k L) g ∧
            RealizesGraph (pathEdges r k L) g (univAdj (r := r) (k := k) hrem)) →
          1 ≤ ∑ g ∈ F, AssignWeight S (pathEdges r k L) g := by
  intro d L Δ
  have hd : 1 ≤ d := by dsimp only [d]; omega
  have hsd : s + d = r := by dsimp only [d]; omega
  -- Ceiling division properties for `L = (r + d - 1) / d`:
  have hmod_lt : (r + d - 1) % d < d := Nat.mod_lt _ (by omega)
  have hdiv_eq : d * L + (r + d - 1) % d = r + d - 1 := Nat.div_add_mod (r + d - 1) d
  rw [Nat.mul_comm d L] at hdiv_eq
  have hLd_ge : r ≤ L * d := by omega
  have hLd_lt : (L - 1) * d < r := by
    have hmul : L * d ≤ r + d - 1 := by omega
    have hL1 : 1 ≤ L := by nlinarith
    have : L * d = (L - 1) * d + d := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega]
      ring
    omega
  have hL : 2 ≤ L := by
    by_contra hlt
    push Not at hlt
    have hL1 : L ≤ 1 := by omega
    have : L * d ≤ d := by nlinarith
    omega
  have hΔlt : Δ < d := by
    have hmul : L * d ≤ r + d - 1 := by omega
    dsimp only [Δ]; omega
  have hrem : (L - 1) * d = s + Δ := by
    have : L * d = (L - 1) * d + d := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega]
      ring
    dsimp only [Δ]; omega
  obtain ⟨hval, hreal⟩ := univ_canonical_realizes (k := k) hs1 hd hL hΔlt hrem hsd hmin_mem hmin
  have hall_one : ∀ g : pathEdges r k L → Matching r,
      ValidAssignment S (pathEdges r k L) g →
      RealizesGraph (pathEdges r k L) g (univAdj (r := r) (k := k) hrem) →
      AssignWeight S (pathEdges r k L) g = 1 := by
    intro g hgval hgreal
    have hminM : ∀ e : pathEdges r k L, s ≤ (g e).size := by
      intro e
      by_contra hlt
      push Not at hlt
      exact hgval e (alpha_lt_min_eq_zero hmin hlt)
    unfold AssignWeight
    refine Finset.prod_eq_one fun e _ => ?_
    rw [univ_all_edges_exact_s hs1 hk hL hd hΔlt hrem hsd hminM hgreal e,
      alpha_min_eq_one hmin_mem hmin]
  refine ⟨hrem, ⟨pathTreeDecomp r k L hL, pathTreeDecomp_width r k L hk hL⟩,
    univAdj_irrefl hrem, fun _ _ => univAdj_symm hrem,
    univAdj_core_clique hs1 hL hΔlt hrem hsd,
    univCanonAssign (by omega) hrem, hval, hreal, hall_one, ?_⟩
  intro F hmem hF
  have hsum : ∑ g ∈ F, AssignWeight S (pathEdges r k L) g = (F.card : ℤ) := by
    calc ∑ g ∈ F, AssignWeight S (pathEdges r k L) g
        = ∑ _g ∈ F, (1 : ℤ) := Finset.sum_congr rfl fun g hg => hall_one g (hF g hg).1 (hF g hg).2
      _ = (F.card : ℤ) := by simp
  rw [hsum]
  have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨_, hmem⟩
  exact_mod_cast hpos

/-!
# Section 7: Complement Symmetry via Minor Monotonicity of Treewidth

For any finite simple graph `G` with a rooted tree decomposition of width `≤ k`, contracting
any subset of edges `E_c` (forming the equivalence relation `~` generated by `E_c`) and
keeping any loop-free subset of edges `E_k` produces a minor `G'` with a rooted tree
decomposition on the SAME tree of width `≤ k`.

For the formal complement application, see ComplementTransfer. With the edge expansion
`A_{\overline{H}}(x, y) = 1 - 1_{x = y} - A_H(x, y)` (for every simple loopless `H`),
this shows `hom(G, \overline{H})` is a `ℤ`-linear combination of `hom(G', H)` over minors
`G'` of `G` with `tw(G') ≤ tw(G) ≤ k`, hence `H₁ ≡_{WL(k)} H₂ ↔ \overline{H₁} ≡_{WL(k)} \overline{H₂}`
for ALL `k ≥ 1`, and therefore `τ_{r, S}(k) = τ_{r, {0..r-1} \ S}(k)` for ALL `r ≥ 2, k ≥ 1`!
-/

/-- Exact adjacency identity for the complement of a simple loopless graph `H`:
`A_{\overline{H}}(x, y) = 1 - δ(x, y) - A_H(x, y)` for ALL `x, y`. -/
theorem complement_adj_indicator {V : Type} [DecidableEq V]
    (adjH : V → V → Prop) [DecidableRel adjH] (hirr : ∀ x, ¬ adjH x x) (x y : V) :
    (if x ≠ y ∧ ¬ adjH x y then (1 : ℤ) else 0) =
      1 - (if x = y then 1 else 0) - (if adjH x y then 1 else 0) := by
  by_cases hxy : x = y
  · subst hxy
    simp [hirr x]
  · by_cases hadj : adjH x y <;> simp [hxy, hadj]

/-- Minor monotonicity of rooted tree decompositions:
Given a rooted tree decomposition `D` of `(V, adjG)` of width `≤ k`, and any subgraph
`adjC ≤ adjG` (edges to contract) and `adjK ≤ adjG` (edges to keep), projecting every
bag along the quotient map `q : V → Q` whose fibers are the `adjC`-connected components
produces a valid rooted tree decomposition of the minor `(Q, adjMinor)` of width `≤ k`! -/
def minorTreeDecomp {V Q T : Type} [DecidableEq Q]
    {adjG adjC adjK : V → V → Prop}
    (hC : ∀ u v, adjC u v → adjG u v)
    (hK : ∀ u v, adjK u v → adjG u v)
    (q : V → Q)
    (hsurj : Function.Surjective q)
    (hfib : ∀ u v, q u = q v ↔ Relation.EqvGen adjC u v)
    (D : RootedTreeDecomp adjG T) :
    RootedTreeDecomp (fun a b : Q => ∃ u v : V, adjK u v ∧ q u = a ∧ q v = b) T where
  root := D.root
  parent := D.parent
  depth := D.depth
  bag := fun t => (D.bag t).image q
  parent_root := D.parent_root
  parent_some_of_ne := D.parent_some_of_ne
  depth_parent := D.depth_parent
  cover_vert := by
    intro a
    obtain ⟨u, rfl⟩ := hsurj a
    obtain ⟨t, ht⟩ := D.cover_vert u
    exact ⟨t, mem_image_of_mem q ht⟩
  cover_edge := by
    rintro a b ⟨u, v, huv, rfl, rfl⟩
    obtain ⟨t, hu, hv⟩ := D.cover_edge u v (hK u v huv)
    exact ⟨t, mem_image_of_mem q hu, mem_image_of_mem q hv⟩
  bag_connected := by
    intro a t₁ t₂ h₁ h₂
    rcases mem_image.mp h₁ with ⟨u₁, hu₁, rfl⟩
    rcases mem_image.mp h₂ with ⟨u₂, hu₂, hq2⟩
    let R := fun x y : T =>
      (D.parent x = some y ∨ D.parent y = some x) ∧
      q u₁ ∈ (D.bag x).image q ∧ q u₁ ∈ (D.bag y).image q
    change Relation.ReflTransGen R t₁ t₂
    have hlift : ∀ (v : V) (s₁ s₂ : T), q v = q u₁ → v ∈ D.bag s₁ → v ∈ D.bag s₂ →
        Relation.ReflTransGen R s₁ s₂ := by
      intro v s₁ s₂ hqv hs₁ hs₂
      have hpath := D.bag_connected v s₁ s₂ hs₁ hs₂
      clear hs₂
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ⟨hstep.1, ?_, ?_⟩
        · rw [← hqv]; exact mem_image_of_mem q hstep.2.1
        · rw [← hqv]; exact mem_image_of_mem q hstep.2.2
    have hstep_adjC : ∀ v w : V, adjC v w → q v = q u₁ →
        ∀ s₁ s₂, v ∈ D.bag s₁ → w ∈ D.bag s₂ → Relation.ReflTransGen R s₁ s₂ := by
      intro v w hvw hqv s₁ s₂ hs₁ hs₂
      obtain ⟨tm, hvm, hwm⟩ := D.cover_edge v w (hC v w hvw)
      have hqw : q w = q u₁ := ((hfib v w).mpr (Relation.EqvGen.rel _ _ hvw)).symm.trans hqv
      exact (hlift v s₁ tm hqv hs₁ hvm).trans (hlift w tm s₂ hqw hwm hs₂)
    have hrel_conn : ∀ v w : V, Relation.EqvGen adjC v w → q v = q u₁ →
        ∀ s₁ s₂, v ∈ D.bag s₁ → w ∈ D.bag s₂ → Relation.ReflTransGen R s₁ s₂ := by
      intro v w hrel
      induction hrel with
      | rel v w hvw => exact hstep_adjC v w hvw
      | refl v => intro hqv s₁ s₂ hs₁ hs₂; exact hlift v s₁ s₂ hqv hs₁ hs₂
      | symm v w hvw ih =>
        intro hqw s₁ s₂ hs₁ hs₂
        have hqv : q v = q u₁ := ((hfib v w).mpr hvw).trans hqw
        have hback := ih hqv s₂ s₁ hs₂ hs₁
        -- Reverse R-path (R is symmetric!)
        clear ih hs₁
        induction hback with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih2 =>
          exact (Relation.ReflTransGen.single ⟨hst.1.symm, hst.2.2, hst.2.1⟩).trans ih2
      | trans v x w hvx hxw ih1 ih2 =>
        intro hqv s₁ s₂ hs₁ hs₂
        obtain ⟨tx, htx⟩ := D.cover_vert x
        have hqx : q x = q u₁ := ((hfib v x).mpr hvx).symm.trans hqv
        exact (ih1 hqv s₁ tx hs₁ htx).trans (ih2 hqx tx s₂ htx hs₂)
    exact hrel_conn u₁ u₂ ((hfib u₁ u₂).mp hq2.symm) rfl t₁ t₂ hu₁ hu₂

theorem minorTreeDecomp_width {V Q T : Type} [DecidableEq Q]
    {adjG adjC adjK : V → V → Prop}
    (hC : ∀ u v, adjC u v → adjG u v)
    (hK : ∀ u v, adjK u v → adjG u v)
    (q : V → Q) (hsurj : Function.Surjective q)
    (hfib : ∀ u v, q u = q v ↔ Relation.EqvGen adjC u v)
    (D : RootedTreeDecomp adjG T) (k : ℕ) (hw : ∀ t, (D.bag t).card ≤ k + 1) :
    ∀ t, ((minorTreeDecomp hC hK q hsurj hfib D).bag t).card ≤ k + 1 := fun t =>
  card_image_le.trans (hw t)

end WLCert
