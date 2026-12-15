/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Reachability avoiding a set, separators, touching sets

`ReachAvoid G X S v` says that `v` can be reached from `X` by a walk avoiding `S`. A set `S`
separates `X` from `Y` if no vertex of `Y` is reachable from `X` avoiding `S`. For a single vertex
`v ∉ S`, the vertices reachable from `v` avoiding `S` form the component of `G - S` containing `v`.
Two sets touch if they meet or are joined by an edge.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- `v` can be reached from a vertex of `X` by a walk avoiding `S`. -/
inductive ReachAvoid (X S : Set V) : V → Prop
  | base {a : V} : a ∈ X → a ∉ S → ReachAvoid X S a
  | step {u v : V} : ReachAvoid X S u → G.Adj u v → v ∉ S → ReachAvoid X S v

/-- `S` separates `X` from `Y`: no walk from `X` to `Y` avoids `S`. -/
def Separates (X Y S : Set V) : Prop := ∀ v, ReachAvoid G X S v → v ∉ Y

/-- `X` and `Y` touch: they meet, or an edge joins them. -/
def Touch (X Y : Set V) : Prop := (X ∩ Y).Nonempty ∨ ∃ a ∈ X, ∃ b ∈ Y, G.Adj a b

variable {G}

namespace ReachAvoid

variable {X S : Set V}

theorem not_mem {v : V} (h : ReachAvoid G X S v) : v ∉ S := by
  cases h with
  | base _ h => exact h
  | step _ _ h => exact h

theorem of_walk {u v : V} (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∉ S)
    (hu : ReachAvoid G X S u) : ReachAvoid G X S v := by
  induction w with
  | nil => exact hu
  | cons h p ih =>
    exact ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      (step hu h (hw _ (List.mem_cons_of_mem _ p.start_mem_support)))

theorem exists_walk {v : V} (h : ReachAvoid G X S v) :
    ∃ a ∈ X, ∃ w : G.Walk a v, ∀ z ∈ w.support, z ∉ S := by
  induction h with
  | base ha haS => exact ⟨_, ha, Walk.nil, by simpa using haS⟩
  | step _ huv hv ih =>
    obtain ⟨a, ha, w, hw⟩ := ih
    refine ⟨a, ha, w.concat huv, fun z hz => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hw z hz
    · exact hv

theorem iff_walk {v : V} :
    ReachAvoid G X S v ↔ ∃ a ∈ X, ∃ w : G.Walk a v, ∀ z ∈ w.support, z ∉ S := by
  refine ⟨exists_walk, ?_⟩
  rintro ⟨a, ha, w, hw⟩
  exact of_walk w hw (base ha (hw a w.start_mem_support))

theorem mono {S' : Set V} (hS : S ⊆ S') {v : V} (h : ReachAvoid G X S' v) :
    ReachAvoid G X S v := by
  induction h with
  | base ha haS => exact base ha fun h => haS (hS h)
  | step _ huv hv ih => exact step ih huv fun h => hv (hS h)

theorem mono_left {X' : Set V} (hX : X ⊆ X') {v : V} (h : ReachAvoid G X S v) :
    ReachAvoid G X' S v := by
  induction h with
  | base ha haS => exact base (hX ha) haS
  | step _ huv hv ih => exact step ih huv hv

theorem trans {u v : V} (hu : ReachAvoid G X S u) (hv : ReachAvoid G {u} S v) :
    ReachAvoid G X S v := by
  induction hv with
  | base ha _ => rw [Set.mem_singleton_iff] at ha; exact ha ▸ hu
  | step _ hxy hy ih => exact step ih hxy hy

theorem symm {u v : V} (h : ReachAvoid G {u} S v) : ReachAvoid G {v} S u := by
  obtain ⟨a, ha, w, hw⟩ := h.exists_walk
  rw [Set.mem_singleton_iff] at ha
  subst ha
  exact iff_walk.2 ⟨v, rfl, w.reverse, fun z hz => hw z (by simpa using hz)⟩

theorem self {v : V} (hv : v ∉ S) : ReachAvoid G {v} S v := base rfl hv

/-- The component of `G - S` containing `v` is connected. -/
theorem reachable_induce {v w : V} (h : ReachAvoid G {v} S w) (hv : v ∉ S) :
    (G.induce {z | ReachAvoid G {v} S z}).Reachable ⟨v, self hv⟩ ⟨w, h⟩ := by
  induction h with
  | base ha _ => rw [Set.mem_singleton_iff] at ha; subst ha; rfl
  | step hu huv hv' ih =>
    exact ih.trans (Adj.reachable (by simpa using huv))

theorem connected_induce {v : V} (hv : v ∉ S) :
    (G.induce {z | ReachAvoid G {v} S z}).Connected := by
  have : Nonempty {z | ReachAvoid G {v} S z} := ⟨⟨v, self hv⟩⟩
  refine Connected.mk fun a b => ?_
  exact (reachable_induce a.2 hv).symm.trans (reachable_induce b.2 hv)

/-- A connected set avoiding `S` lies in one component of `G - S`. -/
theorem of_connected {Z : Set V} (hZ : (G.induce Z).Preconnected) (hZS : ∀ z ∈ Z, z ∉ S)
    {u z : V} (hu : u ∈ Z) (hz : z ∈ Z) : ReachAvoid G {u} S z := by
  obtain ⟨w⟩ := hZ ⟨u, hu⟩ ⟨z, hz⟩
  refine of_walk (w.map (Embedding.induce (G := G) Z).toHom) (fun y hy => ?_) (self (hZS u hu))
  have hy' : y ∈ (w.support).map (Embedding.induce (G := G) Z).toHom := by
    rwa [← Walk.support_map]
  obtain ⟨y', -, rfl⟩ := List.mem_map.1 hy'
  exact hZS _ y'.2

end ReachAvoid

theorem separates_comm {X Y S : Set V} : Separates G X Y S ↔ Separates G Y X S := by
  suffices h : ∀ {X Y : Set V}, Separates G X Y S → Separates G Y X S from ⟨h, h⟩
  intro X Y h v hv hvX
  obtain ⟨b, hb, w, hw⟩ := hv.exists_walk
  exact h b (ReachAvoid.iff_walk.2 ⟨v, hvX, w.reverse, fun z hz => hw z (by simpa using hz)⟩) hb

/-- Two sets of vertices reachable from either side of a separator are disjoint. -/
theorem Separates.disjoint {X Y S : Set V} (h : Separates G X Y S) {v : V}
    (hX : ReachAvoid G X S v) (hY : ReachAvoid G Y S v) : False := by
  obtain ⟨b, hb, w, hw⟩ := hY.exists_walk
  exact h b (ReachAvoid.of_walk w.reverse (fun z hz => hw z (by simpa using hz)) hX) hb

theorem Touch.symm {X Y : Set V} (h : Touch G X Y) : Touch G Y X := by
  rcases h with ⟨v, hv⟩ | ⟨a, ha, b, hb, hab⟩
  · exact Or.inl ⟨v, hv.2, hv.1⟩
  · exact Or.inr ⟨b, hb, a, ha, hab.symm⟩

theorem Touch.mono {X Y X' Y' : Set V} (h : Touch G X Y) (hX : X ⊆ X') (hY : Y ⊆ Y') :
    Touch G X' Y' := by
  rcases h with ⟨v, hv⟩ | ⟨a, ha, b, hb, hab⟩
  · exact Or.inl ⟨v, hX hv.1, hY hv.2⟩
  · exact Or.inr ⟨a, hX ha, b, hY hb, hab⟩

end HomIndist
