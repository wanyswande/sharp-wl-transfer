/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.Frozen.RSLineGraph
public import Mathlib.Data.Fintype.Prod

/-!
# The `(r,S)`-line graph and its ordered version

`rsLineGraph r S H` (Definition 1.4 of arXiv:2611.05366v1, frozen in
`WLTransfer/Frozen/RSLineGraph.lean`) has the `r`-cliques of `H` as vertices, and two cliques are
adjacent when they are distinct and their intersection size lies in `S`.

The ordered version has the ordered `r`-cliques (injective tuples with pairwise adjacent entries) as
vertices. Two tuples are adjacent when their images are distinct and their *coincidence set*
`{(i, j) | f i = g j}` has size in `S`. For injective tuples that size is the size of the
intersection of the images, so the ordered graph replaces every clique by its `r!` orderings, as
non-adjacent twins.
-/

@[expose] public section

namespace WLTransfer

open SimpleGraph

variable {W : Type*} {r : ℕ}

/-- Ordered `r`-cliques of `H`: tuples whose entries are pairwise adjacent. -/
abbrev OrdClique (r : ℕ) (H : SimpleGraph W) :=
  {f : Fin r → W // ∀ i j, i ≠ j → H.Adj (f i) (f j)}

theorem OrdClique.injective {H : SimpleGraph W} (f : OrdClique r H) : Function.Injective f.1 :=
  fun i j hij => by
    by_contra hne
    exact (f.2 i j hne).ne hij

/-- The coincidence set `{(i, j) | f i = g j}` of two tuples. -/
def coinc [DecidableEq W] (f g : Fin r → W) : Finset (Fin r × Fin r) :=
  Finset.univ.filter fun p => f p.1 = g p.2

/-- For injective tuples, the coincidence set has the size of the intersection of the images. -/
theorem card_coinc [DecidableEq W] {f g : Fin r → W} (hf : Function.Injective f)
    (hg : Function.Injective g) :
    (coinc f g).card = (Finset.univ.image f ∩ Finset.univ.image g).card := by
  refine Finset.card_bij (fun p _ => f p.1) ?_ ?_ ?_
  · intro p hp
    simp only [coinc, Finset.mem_filter] at hp
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨p.1, rfl⟩, ⟨p.2, hp.2.symm⟩⟩
  · intro p hp q hq hpq
    simp only [coinc, Finset.mem_filter] at hp hq
    have h1 : p.1 = q.1 := hf hpq
    have h2 : p.2 = q.2 := hg (by rw [← hp.2, ← hq.2, hpq])
    exact Prod.ext h1 h2
  · intro w hw
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩ := hw
    exact ⟨(i, j), by simp [coinc, hj], rfl⟩

theorem card_coinc_comm [DecidableEq W] {f g : Fin r → W} (hf : Function.Injective f)
    (hg : Function.Injective g) : (coinc f g).card = (coinc g f).card := by
  rw [card_coinc hf hg, card_coinc hg hf, Finset.inter_comm]

/-- The ordered `(r,S)`-line graph. -/
def ordRSLineGraph (r : ℕ) (S : Finset ℕ) [DecidableEq W] (H : SimpleGraph W) :
    SimpleGraph (OrdClique r H) where
  Adj f g := Finset.univ.image f.1 ≠ Finset.univ.image g.1 ∧ (coinc f.1 g.1).card ∈ S
  symm.symm f g h := ⟨h.1.symm, by rw [card_coinc_comm g.injective f.injective]; exact h.2⟩
  loopless.irrefl f h := h.1 rfl

/-- The image of an ordered clique is a clique of size `r`. -/
theorem OrdClique.isNClique_image [DecidableEq W] {H : SimpleGraph W} (f : OrdClique r H) :
    H.IsNClique r (Finset.univ.image f.1) := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact f.2 i j (fun h => hab (h ▸ rfl))
  · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]

/-- Forgetting the order of an ordered clique. -/
def OrdClique.toClique [DecidableEq W] {H : SimpleGraph W} (f : OrdClique r H) :
    {P : Finset W // H.IsNClique r P} :=
  ⟨Finset.univ.image f.1, f.isNClique_image⟩

theorem ordRSLineGraph_adj_iff [DecidableEq W] {S : Finset ℕ} {H : SimpleGraph W}
    (f g : OrdClique r H) :
    (ordRSLineGraph r S H).Adj f g ↔ (rsLineGraph r S H).Adj f.toClique g.toClique := by
  simp only [ordRSLineGraph, rsLineGraph, OrdClique.toClique, ne_eq, Subtype.mk.injEq]
  rw [card_coinc f.injective g.injective]

end WLTransfer
