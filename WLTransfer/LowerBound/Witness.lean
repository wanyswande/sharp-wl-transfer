/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.Expansion.Quotient
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import HomIndist.Basic.Treewidth

/-!
# The witness graph `G*` and its canonical expansion

Let `n = 2p`. The vertices of the witness graph `G*` are the edges `(x, y)`, `x < y`, of the
complete graph on `Fin n`. The perfect matching `m(z) = {2⌊z/2⌋, 2⌊z/2⌋ + 1}` pairs up the vertices.
Two edges `u ≠ v` of `K_n` are adjacent in `G*` when they share a vertex `z` and one of them is
`m(z)` (Definition 4.11 of arXiv:2611.05366v1).

The canonical assignment identifies, along every edge of `G*`, the slots that carry the same vertex
of `K_n`: `g*(u, v) = coinc(u, v)`. The expansion is then `K_n`, because every edge through `z` is
joined to `m(z)` in `G*` (Lemmas 4.10 and 4.12).
-/

@[expose] public section

namespace WLTransfer

open SimpleGraph HomIndist Relation

variable (p : ℕ)

/-- The vertices of the witness graph: edges `(x, y)`, `x < y`, of `K_{2p}`. -/
def WV : Type := {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2}

instance : Fintype (WV p) := by unfold WV; infer_instance
instance : LinearOrder (WV p) :=
  LinearOrder.lift' (fun e : WV p => finProdFinEquiv e.1)
    (finProdFinEquiv.injective.comp Subtype.val_injective)

variable {p}

/-- The two endpoints of an edge, as a tuple. -/
def tup (u : WV p) : Fin 2 → Fin (2 * p) := ![u.1.1, u.1.2]

theorem tup_injective (u : WV p) : Function.Injective (tup u) := by
  have hne : u.1.1 ≠ u.1.2 := ne_of_lt u.2
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [tup]

/-- `z` is an endpoint of `u`. -/
def Mem (z : Fin (2 * p)) (u : WV p) : Prop := u.1.1 = z ∨ u.1.2 = z

theorem mem_iff_exists (z : Fin (2 * p)) (u : WV p) : Mem z u ↔ ∃ i, tup u i = z := by
  constructor
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The matching edge `m(z) = {2⌊z/2⌋, 2⌊z/2⌋ + 1}`. -/
def matchEdge (z : Fin (2 * p)) : WV p :=
  ⟨(⟨2 * (z.val / 2), by omega⟩, ⟨2 * (z.val / 2) + 1, by omega⟩), by
    simp [Fin.lt_def]⟩

/-- The slot of `m(z)` that carries `z`. -/
def matchSlot (z : Fin (2 * p)) : Fin 2 := ⟨z.val % 2, Nat.mod_lt _ (by decide)⟩

theorem tup_matchEdge_matchSlot (z : Fin (2 * p)) : tup (matchEdge z) (matchSlot z) = z := by
  have hdm := Nat.div_add_mod z.val 2
  rcases (show z.val % 2 = 0 ∨ z.val % 2 = 1 by omega) with h | h
  · rw [show matchSlot z = 0 from Fin.ext h]
    apply Fin.ext
    simp only [tup, matchEdge, Matrix.cons_val_zero]
    omega
  · rw [show matchSlot z = 1 from Fin.ext h]
    apply Fin.ext
    simp only [tup, matchEdge, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega

theorem mem_matchEdge (z : Fin (2 * p)) : Mem z (matchEdge z) :=
  (mem_iff_exists _ _).2 ⟨_, tup_matchEdge_matchSlot z⟩

variable (p)

/-- The witness graph `G*` (Definition 4.11). -/
def witness : SimpleGraph (WV p) where
  Adj u v := u ≠ v ∧ ∃ z, Mem z u ∧ Mem z v ∧ (u = matchEdge z ∨ v = matchEdge z)
  symm.symm _ _ h := by
    obtain ⟨hne, z, hu, hv, h⟩ := h
    exact ⟨hne.symm, z, hv, hu, h.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- The canonical assignment: identify slots carrying the same vertex of `K_n`. -/
def gstar (e : OEdge (witness p)) : Finset (Fin 2 × Fin 2) := coinc (tup e.1.1) (tup e.1.2)

variable {p}

/-- The vertex of `K_n` carried by a class of slots. -/
def val : GexV (witness p) (gstar p) → Fin (2 * p) :=
  Quot.lift (fun x => tup x.1 x.2) (by
    rintro x y ⟨e, he, h1, h2⟩
    simp only [gstar, coinc, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [h1, h2]
    exact he)

@[simp] theorem val_mk (x : WV p × Fin 2) :
    val (Quot.mk (gexRel (witness p) (gstar p)) x) = tup x.1 x.2 := rfl

/-- Every slot is identified with the slot of the matching edge that carries the same vertex. -/
theorem mk_eq_mk_matchEdge (x : WV p × Fin 2) :
    Quot.mk (gexRel (witness p) (gstar p)) x =
      Quot.mk _ (matchEdge (tup x.1 x.2), matchSlot (tup x.1 x.2)) := by
  set z := tup x.1 x.2 with hz
  by_cases hx : x.1 = matchEdge z
  · have h2 : x.2 = matchSlot z := by
      apply tup_injective (matchEdge z)
      rw [tup_matchEdge_matchSlot, ← hx]
    rw [show x = (x.1, x.2) from rfl, hx, h2]
  · have hcoinc : tup x.1 x.2 = tup (matchEdge z) (matchSlot z) := by
      rw [tup_matchEdge_matchSlot]
    have hadj : (witness p).Adj x.1 (matchEdge z) :=
      ⟨hx, z, (mem_iff_exists _ _).2 ⟨x.2, rfl⟩, mem_matchEdge z, Or.inr rfl⟩
    rcases lt_or_gt_of_ne hx with hlt | hlt
    · apply Quot.sound
      refine ⟨⟨(x.1, matchEdge z), hlt, hadj⟩, ?_, rfl, rfl⟩
      simp [gstar, coinc, hcoinc]
    · apply (Quot.sound _).symm
      refine ⟨⟨(matchEdge z, x.1), hlt, hadj.symm⟩, ?_, rfl, rfl⟩
      simp [gstar, coinc, hcoinc]

theorem val_injective : Function.Injective (val (p := p)) := by
  intro a b h
  induction a using Quot.ind with
  | mk x =>
  induction b using Quot.ind with
  | mk y =>
  rw [mk_eq_mk_matchEdge x, mk_eq_mk_matchEdge y]
  simp only [val_mk] at h
  rw [h]

theorem val_surjective : Function.Surjective (val (p := p)) :=
  fun z => ⟨Quot.mk _ (matchEdge z, matchSlot z), tup_matchEdge_matchSlot z⟩

/-- The edge `{x, y}` of `K_n` for `x ≠ y`. -/
def edgeOf {x y : Fin (2 * p)} (h : x ≠ y) : WV p :=
  if hxy : x < y then ⟨(x, y), hxy⟩ else ⟨(y, x), lt_of_le_of_ne (not_lt.1 hxy) (Ne.symm h)⟩

theorem exists_slots_of_ne {x y : Fin (2 * p)} (h : x ≠ y) :
    ∃ i j, i ≠ j ∧ tup (edgeOf h) i = x ∧ tup (edgeOf h) j = y := by
  by_cases hxy : x < y
  · exact ⟨0, 1, by decide, by simp [edgeOf, hxy, tup], by simp [edgeOf, hxy, tup]⟩
  · exact ⟨1, 0, by decide, by simp [edgeOf, hxy, tup], by simp [edgeOf, hxy, tup]⟩

/-- The canonical expansion of `G*` is `K_n` (Lemmas 4.10 and 4.12). -/
noncomputable def gexIsoTop : gexGraph (witness p) (gstar p) ≃g (⊤ : SimpleGraph (Fin (2 * p))) where
  toEquiv := Equiv.ofBijective val ⟨val_injective, val_surjective⟩
  map_rel_iff' {a b} := by
    show (⊤ : SimpleGraph (Fin (2 * p))).Adj (val a) (val b) ↔ _
    rw [top_adj]
    constructor
    · intro hne
      obtain ⟨i, j, hij, hi, hj⟩ := exists_slots_of_ne hne
      have ha : Quot.mk (gexRel (witness p) (gstar p)) (edgeOf hne, i) = a :=
        val_injective (by rw [val_mk, hi])
      have hb : Quot.mk (gexRel (witness p) (gstar p)) (edgeOf hne, j) = b :=
        val_injective (by rw [val_mk, hj])
      exact ⟨fun hab => hne (congrArg val hab), Or.inl ⟨edgeOf hne, i, j, hij, ha, hb⟩⟩
    · rintro ⟨-, ⟨u, i, j, hij, rfl, rfl⟩ | ⟨u, i, j, hij, rfl, rfl⟩⟩
      · simpa using (tup_injective u).ne hij
      · simpa using ((tup_injective u).ne hij).symm

/-- The canonical expansion has no loops: the two slots of an edge carry different vertices. -/
theorem gexLoopless_gstar : GexLoopless (witness p) (gstar p) := by
  intro u i j hij h
  have := congrArg val h
  simp only [val_mk] at this
  exact hij (tup_injective u this)

/-- The matching edge `{2a, 2a+1}` indexed by `a : Fin p`. -/
def matchEdge' (a : Fin p) : WV p :=
  ⟨(⟨2 * a.val, by omega⟩, ⟨2 * a.val + 1, by omega⟩), by simp [Fin.lt_def]⟩

theorem matchEdge_eq (z : Fin (2 * p)) : matchEdge z = matchEdge' ⟨z.val / 2, by omega⟩ := rfl

/-- The bags of the star decomposition of `G*`: the matching edges in the centre, and
`{f, m(f₁), m(f₂)}` at the leaf `f`. -/
def witnessBag : Option (WV p) → Finset (WV p)
  | none => Finset.univ.image matchEdge
  | some f => {f, matchEdge f.1.1, matchEdge f.1.2}

theorem mem_witnessBag_none {w : WV p} : w ∈ witnessBag none ↔ ∃ z, matchEdge z = w := by
  simp [witnessBag]

theorem mem_witnessBag_some {w f : WV p} :
    w ∈ witnessBag (some f) ↔ w = f ∨ w = matchEdge f.1.1 ∨ w = matchEdge f.1.2 := by
  simp [witnessBag]

/-- `tw(G*) ≤ p - 1` for `p ≥ 3`, so `tw(G*) ≤ k` when `p = k + 1 ≥ 3` (Lemma 4.12). -/
theorem treewidthLE_witness (hp : 3 ≤ p) : TreewidthLE (witness p) (p - 1) := by
  classical
  rw [treewidthLE_iff]
  refine ⟨Option (WV p), inferInstance, starGraph none, witnessBag,
    ⟨isTree_starGraph none, ?_, ?_, ?_, ?_⟩⟩
  · intro w
    exact ⟨some w, mem_witnessBag_some.2 (Or.inl rfl)⟩
  · rintro u v ⟨-, z, hu, hv, h | h⟩
    · -- `u = m(z)` and `z ∈ v`: the leaf bag of `v`
      refine ⟨some v, ?_, mem_witnessBag_some.2 (Or.inl rfl)⟩
      rcases hv with hv | hv <;> rw [mem_witnessBag_some, h, ← hv] <;> simp
    · refine ⟨some u, mem_witnessBag_some.2 (Or.inl rfl), ?_⟩
      rcases hu with hu | hu <;> rw [mem_witnessBag_some, h, ← hu] <;> simp
  · intro w
    rw [connected_iff_exists_forall_reachable]
    by_cases hw : ∃ z, matchEdge z = w
    · -- a matching edge: every bag containing it is joined to the centre
      refine ⟨⟨none, mem_witnessBag_none.2 hw⟩, fun t => ?_⟩
      rcases t with ⟨_ | f, ht⟩
      · exact Reachable.refl _
      · exact Adj.reachable (by simp [starGraph_adj])
    · -- otherwise only its own leaf bag contains it
      refine ⟨⟨some w, mem_witnessBag_some.2 (Or.inl rfl)⟩, fun t => ?_⟩
      rcases t with ⟨_ | f, ht⟩
      · exact (hw (mem_witnessBag_none.1 ht)).elim
      · rcases mem_witnessBag_some.1 ht with h | h | h
        · subst h; exact Reachable.refl _
        · exact (hw ⟨_, h.symm⟩).elim
        · exact (hw ⟨_, h.symm⟩).elim
  · rintro (_ | f)
    · calc (witnessBag (p := p) none).card ≤ (Finset.univ.image (matchEdge' (p := p))).card := by
            apply Finset.card_le_card
            intro w hw
            obtain ⟨z, rfl⟩ := mem_witnessBag_none.1 hw
            rw [matchEdge_eq]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
        _ ≤ p - 1 + 1 := by rw [Finset.card_univ, Fintype.card_fin]; omega
    · exact (Finset.card_le_three).trans (by omega)

end WLTransfer
