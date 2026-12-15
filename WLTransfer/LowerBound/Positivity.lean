/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.LowerBound.Witness
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Positivity of the coefficient of `K_n`

For the line graph (`r = 2`, `S = {1}`), every edge of a gadget expansion is the image of the fibre
edge `{[(w, 0)], [(w, 1)]}` of some vertex `w`, so an expansion has at most `|V(G)|` edges (the edge
budget, Lemma 4.5). If an expansion of the witness graph `G*` is isomorphic to `K_n`, it has exactly
`|V(G*)|` edges, so the fibre edges are all distinct, and no edge of `G*` can carry two
identifications. Hence every assignment in the isomorphism class of `K_n` has coefficient `0` or
`1`, and the canonical assignment has coefficient `1` (Lemma 4.14).
-/

@[expose] public section

namespace WLTransfer

open SimpleGraph HomIndist Relation

theorem sym2_fin_two {α : Type*} (f : Fin 2 → α) {i j : Fin 2} (h : i ≠ j) :
    s(f i, f j) = s(f 0, f 1) := by
  fin_cases i <;> fin_cases j <;> simp_all [Sym2.eq_swap]

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  {g : OEdge G → Finset (Fin 2 × Fin 2)}

/-- The fibre edge of `w` in a loopless expansion. -/
def fibreEdge (hL : GexLoopless G g) (w : V) : (gexGraph G g).edgeSet :=
  ⟨s(Quot.mk _ (w, 0), Quot.mk _ (w, 1)),
    ⟨hL w 0 1 (by decide), Or.inl ⟨w, 0, 1, by decide, rfl, rfl⟩⟩⟩

omit [Fintype V] in
/-- Every edge of a loopless expansion is a fibre edge (the edge budget). -/
theorem fibreEdge_surjective (hL : GexLoopless G g) : Function.Surjective (fibreEdge hL) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
  obtain ⟨-, ⟨w, i, j, hij, ha, hb⟩ | ⟨w, i, j, hij, ha, hb⟩⟩ := he
  · refine ⟨w, Subtype.ext ?_⟩
    show s(Quot.mk (gexRel G g) (w, 0), Quot.mk _ (w, 1)) = s(a, b)
    rw [← sym2_fin_two (fun i => Quot.mk (gexRel G g) (w, i)) hij]
    simp only at ha hb
    rw [ha, hb]
  · refine ⟨w, Subtype.ext ?_⟩
    show s(Quot.mk (gexRel G g) (w, 0), Quot.mk _ (w, 1)) = s(a, b)
    rw [← sym2_fin_two (fun i => Quot.mk (gexRel G g) (w, i)) hij]
    simp only at ha hb
    rw [ha, hb, Sym2.eq_swap]

/-- If a loopless expansion has as many edges as `G` has vertices, no edge of `G` carries two
identifications. -/
theorem card_le_one_of_card_edgeSet (hL : GexLoopless G g)
    (hcard : Nat.card (gexGraph G g).edgeSet = Nat.card V) (e : OEdge G) : (g e).card ≤ 1 := by
  have hinj : Function.Injective (fibreEdge hL) :=
    ((Nat.bijective_iff_surjective_and_card _).2 ⟨fibreEdge_surjective hL, hcard.symm⟩).1
  by_contra h
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.1 (show 1 < (g e).card by omega)
  have h₁ : Quot.mk (gexRel G g) (e.1.1, q₁.1) = Quot.mk _ (e.1.2, q₁.2) :=
    Quot.sound ⟨e, hq₁, rfl, rfl⟩
  have h₂ : Quot.mk (gexRel G g) (e.1.1, q₂.1) = Quot.mk _ (e.1.2, q₂.2) :=
    Quot.sound ⟨e, hq₂, rfl, rfl⟩
  have hi : q₁.1 ≠ q₂.1 := by
    intro hi
    have hj : q₁.2 ≠ q₂.2 := fun hj => hne (Prod.ext hi hj)
    exact hL e.1.2 q₁.2 q₂.2 hj (h₁.symm.trans (hi ▸ h₂))
  have hj : q₁.2 ≠ q₂.2 := by
    intro hj
    exact hL e.1.1 q₁.1 q₂.1 hi (h₁.trans (hj ▸ h₂.symm))
  have heq : fibreEdge hL e.1.1 = fibreEdge hL e.1.2 := by
    apply Subtype.ext
    show s(Quot.mk (gexRel G g) (e.1.1, 0), Quot.mk _ (e.1.1, 1)) =
      s(Quot.mk (gexRel G g) (e.1.2, 0), Quot.mk _ (e.1.2, 1))
    rw [← sym2_fin_two (fun i => Quot.mk (gexRel G g) (e.1.1, i)) hi,
      ← sym2_fin_two (fun i => Quot.mk (gexRel G g) (e.1.2, i)) hj]
    simp only [h₁, h₂]
  exact (ne_of_lt e.2.1) (hinj heq)

variable [DecidableRel G.Adj]

/-- The coefficient `∏_e μ_{1}(g e)`. -/
def coeff (g : OEdge G → Finset (Fin 2 × Fin 2)) : ℤ := ∏ e, moebius (indS {1}) (g e)

theorem moebius_indS_one_empty : moebius (indS {1}) (∅ : Finset (Fin 2 × Fin 2)) = 0 := by
  simp [indS]

theorem moebius_indS_one_singleton (q : Fin 2 × Fin 2) : moebius (indS {1}) {q} = 1 := by
  rw [moebius_singleton]
  simp [indS]

theorem moebius_indS_one_of_card_le_one {M : Finset (Fin 2 × Fin 2)} (h : M.card ≤ 1) :
    moebius (indS {1}) M = 0 ∨ moebius (indS {1}) M = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · rw [Finset.card_eq_zero.1 h]; exact Or.inl moebius_indS_one_empty
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h; exact Or.inr (moebius_indS_one_singleton q)

theorem coeff_nonneg (h : ∀ e, (g e).card ≤ 1) : 0 ≤ coeff g :=
  Finset.prod_nonneg fun e _ => by
    rcases moebius_indS_one_of_card_le_one (h e) with h | h <;> simp [h]

theorem coeff_eq_one (h : ∀ e, (g e).card = 1) : coeff g = 1 :=
  Finset.prod_eq_one fun e _ => by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (h e)
    rw [hq, moebius_indS_one_singleton]

/-! ### The witness graph -/

variable {p : ℕ}

/-- In the canonical expansion, distinct vertices of `G*` have distinct fibre edges. -/
theorem fibreEdge_gstar_injective :
    Function.Injective (fibreEdge (gexLoopless_gstar (p := p))) := by
  intro u v h
  have h' := congrArg (fun e => Sym2.map val e.1) h
  simp only [fibreEdge, Sym2.map_mk, val_mk] at h'
  rcases Sym2.eq_iff.1 h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Subtype.ext (Prod.ext h₁ h₂)
  · have hu := u.2
    have hv := v.2
    simp only [tup, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₁ h₂
    rw [Fin.lt_def] at hu hv
    rw [Fin.ext_iff] at h₁ h₂
    omega

theorem natCard_edgeSet_gstar :
    Nat.card (gexGraph (witness p) (gstar p)).edgeSet = Nat.card (WV p) :=
  (Nat.card_congr (Equiv.ofBijective _ ⟨fibreEdge_gstar_injective,
    fibreEdge_surjective gexLoopless_gstar⟩)).symm

/-- An expansion of `G*` isomorphic to `K_n` has exactly `|V(G*)|` edges. -/
theorem natCard_edgeSet_of_iso {g : OEdge (witness p) → Finset (Fin 2 × Fin 2)}
    (φ : gexGraph (witness p) g ≃g (⊤ : SimpleGraph (Fin (2 * p)))) :
    Nat.card (gexGraph (witness p) g).edgeSet = Nat.card (WV p) := by
  rw [← natCard_edgeSet_gstar]
  exact Nat.card_congr (Iso.mapEdgeSet (φ.trans gexIsoTop.symm))

/-- The canonical assignment puts exactly one identification on every edge of `G*`. -/
theorem card_gstar (e : OEdge (witness p)) : (gstar p e).card = 1 := by
  refine le_antisymm (card_le_one_of_card_edgeSet gexLoopless_gstar natCard_edgeSet_gstar e) ?_
  obtain ⟨-, z, hu, hv, -⟩ := e.2.2
  obtain ⟨i, hi⟩ := (mem_iff_exists _ _).1 hu
  obtain ⟨j, hj⟩ := (mem_iff_exists _ _).1 hv
  exact Finset.card_pos.2 ⟨(i, j), by simp [gstar, coinc, hi, hj]⟩

end WLTransfer
