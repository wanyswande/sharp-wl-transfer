/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.Expansion.Quotient
public import HomIndist.Treewidth.Forest

/-!
# Gadget expansions of forests have treewidth at most `r - 1`

Every edge of `gexGraph G g` joins two slots of one vertex of `G`, and identifications only join
slots of `G`-adjacent vertices. So for any tree `T ≥ G` on the vertices of `G`, the bags
`{[(u, i)] | i}` indexed by `T` form a tree decomposition of `gexGraph G g` of width at most
`r - 1`. A forest has such a spanning tree. This is Lemma 5.17 of arXiv:2611.05366v1, and
Prop 4.17 for `r = 2` (where "forest" is "treewidth at most 1"). It needs neither Lemma 4.16 nor the
componentwise reduction "forests follow componentwise".
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist Relation

variable {V : Type} [Fintype V] [LinearOrder V] {r : ℕ} {G : SimpleGraph V}

/-- The gadget expansion of a forest has treewidth at most `r - 1`. -/
theorem treewidthLE_gexGraph_of_isAcyclic (hG : G.IsAcyclic)
    (g : OEdge G → Finset (Fin r × Fin r)) : TreewidthLE (gexGraph G g) (r - 1) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · -- no vertices at all
    have : IsEmpty (GexV G g) := ⟨fun a => by
      induction a using Quot.ind with
      | mk x => exact isEmptyElim x.1⟩
    have := Fintype.ofFinite (GexV G g)
    exact treewidthLE_of_card_le _ (by simp)
  obtain ⟨T, hGT, hT⟩ := exists_isTree_le_of_isAcyclic hG
  rw [treewidthLE_iff]
  let B : V → Finset (GexV G g) := fun u => Finset.univ.image fun i => Quot.mk _ (u, i)
  have memB : ∀ {u i}, Quot.mk (gexRel G g) (u, i) ∈ B u := fun {u i} =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨V, inferInstance, T, B, ⟨hT, ?_, ?_, ?_, ?_⟩⟩
  · intro a
    induction a using Quot.ind with
    | mk x => exact ⟨x.1, memB⟩
  · rintro a b ⟨-, hab⟩
    rcases hab with ⟨u, i, j, -, rfl, rfl⟩ | ⟨u, i, j, -, rfl, rfl⟩ <;> exact ⟨u, memB, memB⟩
  · intro a
    let U : Set V := {u | a ∈ B u}
    have memU : ∀ {x : V × Fin r}, Quot.mk _ x = a → x.1 ∈ U := by
      intro x hx
      show a ∈ B x.1
      rw [← hx]
      exact memB
    have chain : ∀ x y, EqvGen (gexRel G g) x y → ∀ hx : Quot.mk _ x = a,
        ∀ hy : Quot.mk _ y = a, (T.induce U).Reachable ⟨x.1, memU hx⟩ ⟨y.1, memU hy⟩ := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        intro hx hy
        obtain ⟨e, -, h1, h2⟩ := hr
        refine Adj.reachable ?_
        rw [induce_adj]
        show T.Adj x.1 y.1
        rw [h1, h2]
        exact hGT e.2.2
      | refl x => exact fun _ _ => Reachable.refl _
      | symm x y _ ih => exact fun hy hx => (ih hx hy).symm
      | trans x y z hxy _ ih₁ ih₂ =>
        intro hx hz
        have hy : Quot.mk (gexRel G g) y = a := (Quot.eqvGen_sound hxy).symm.trans hx
        exact (ih₁ hx hy).trans (ih₂ hy hz)
    obtain ⟨x₀, hx₀⟩ := Quot.exists_rep a
    refine (connected_iff _).2 ⟨fun s t => ?_, ⟨⟨x₀.1, memU hx₀⟩⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (show a ∈ B s from s.2)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (show a ∈ B t from t.2)
    exact chain (s.1, i) (t.1, j) (Quot.eqvGen_exact (hi.trans hj.symm)) hi hj
  · intro u
    calc (B u).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ ≤ r - 1 + 1 := by rw [Finset.card_univ, Fintype.card_fin]; omega

end WLTransfer
