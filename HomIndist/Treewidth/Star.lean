/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Treewidth.Partial
public import HomIndist.Treewidth.Separation
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Components of `G - S` and the star decomposition

`compAvoid G S v` is the component of `G - S` containing `v ∉ S`. If `|S| ≤ k + 1`, the star whose
centre has bag `S` and whose leaves have bags `C ∪ S`, one for each component `C` of `G - S`, is a
partial decomposition of width `k` whose flaps are components of `G - S`.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The vertices reachable from `v` avoiding `S`: for `v ∉ S`, the component of `G - S`
containing `v`. -/
noncomputable def compAvoid (S : Finset V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z => ReachAvoid G {v} ↑S z

variable {G}

theorem mem_compAvoid {S : Finset V} {v z : V} :
    z ∈ compAvoid G S v ↔ ReachAvoid G {v} ↑S z := by
  classical
  simp [compAvoid]

theorem coe_compAvoid (S : Finset V) (v : V) :
    (↑(compAvoid G S v) : Set V) = {z | ReachAvoid G {v} ↑S z} := by
  ext z
  simp [mem_compAvoid]

theorem mem_compAvoid_self {S : Finset V} {v : V} (hv : v ∉ S) : v ∈ compAvoid G S v :=
  mem_compAvoid.2 (ReachAvoid.self (by simpa using hv))

theorem not_mem_of_mem_compAvoid {S : Finset V} {v z : V} (hz : z ∈ compAvoid G S v) : z ∉ S :=
  fun h => (mem_compAvoid.1 hz).not_mem (by simpa using h)

theorem mem_compAvoid_of_adj {S : Finset V} {v u z : V} (hu : u ∈ compAvoid G S v)
    (huz : G.Adj u z) (hz : z ∉ S) : z ∈ compAvoid G S v :=
  mem_compAvoid.2 ((mem_compAvoid.1 hu).step huz (by simpa using hz))

theorem compAvoid_eq_of_mem {S : Finset V} {v u : V} (hu : u ∈ compAvoid G S v) :
    compAvoid G S u = compAvoid G S v := by
  have hu' := mem_compAvoid.1 hu
  ext z
  rw [mem_compAvoid, mem_compAvoid]
  exact ⟨fun h => hu'.trans h, fun h => hu'.symm.trans h⟩

theorem compAvoid_mono {S S' : Finset V} (hS : S ⊆ S') (v : V) :
    compAvoid G S' v ⊆ compAvoid G S v := fun z hz =>
  mem_compAvoid.2 ((mem_compAvoid.1 hz).mono (by simpa using hS))

theorem connected_induce_compAvoid {S : Finset V} {v : V} (hv : v ∉ S) :
    (G.induce ↑(compAvoid G S v)).Connected := by
  rw [coe_compAvoid]
  exact ReachAvoid.connected_induce (by simpa using hv)

/-- A connected set avoiding `S` lies in the component of `G - S` of any of its vertices. -/
theorem subset_compAvoid {S : Finset V} {Z : Set V} (hZ : (G.induce Z).Preconnected)
    (hZS : ∀ z ∈ Z, z ∉ S) {v : V} (hv : v ∈ Z) : Z ⊆ ↑(compAvoid G S v) := fun z hz =>
  mem_compAvoid.2 (ReachAvoid.of_connected hZ (by simpa using hZS) hv hz)

/-- Touching components of `G - S` are equal. -/
theorem compAvoid_eq_of_touch {S : Finset V} {v w : V}
    (h : Touch G ↑(compAvoid G S v) ↑(compAvoid G S w)) : compAvoid G S v = compAvoid G S w := by
  obtain ⟨u, hu₁, hu₂⟩ : ∃ u, u ∈ compAvoid G S v ∧ u ∈ compAvoid G S w := by
    rcases h with ⟨u, hu⟩ | ⟨a, ha, b, hb, hab⟩
    · exact ⟨u, hu.1, hu.2⟩
    · exact ⟨b, mem_compAvoid_of_adj ha hab (not_mem_of_mem_compAvoid hb), hb⟩
  rw [← compAvoid_eq_of_mem hu₁, compAvoid_eq_of_mem hu₂]

/-- **The star decomposition from `S`.** -/
theorem exists_star_decomp {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} (hS : S.card ≤ k + 1) :
    ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (W : ι → Finset V),
      IsPartialDecomp G Set.univ T W k ∧
        ∀ t Z, IsFlapAt T W k t Z → ∃ v, v ∉ S ∧ Z = compAvoid G S v := by
  classical
  let comps : Finset (Finset V) := (Finset.univ.filter (· ∉ S)).image (compAvoid G S)
  let ι := Option {C // C ∈ comps}
  let T : SimpleGraph ι := starGraph none
  let W : ι → Finset V := fun t => t.elim S fun C => C.1 ∪ S
  have hcomp : ∀ C : {C // C ∈ comps}, ∃ v, v ∉ S ∧ C.1 = compAvoid G S v := by
    intro C
    obtain ⟨v, hv, hC⟩ := Finset.mem_image.1 C.2
    exact ⟨v, (Finset.mem_filter.1 hv).2, hC.symm⟩
  let leaf : ∀ v, v ∉ S → ι := fun v hv =>
    some ⟨compAvoid G S v, Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩⟩
  have hTadj : ∀ C : {C // C ∈ comps}, ∀ s, T.Adj (some C) s → s = none := by
    intro C s h
    rw [starGraph_adj] at h
    rcases h.2 with h | h
    · cases h
    · exact h
  refine ⟨ι, inferInstance, T, W, ⟨isTree_starGraph _, fun _ _ _ => trivial, fun v _ => ?_,
    fun u v _ _ huv => ?_, fun v _ => ?_, fun t ht => ?_⟩, fun t Z hZ => ?_⟩
  · by_cases hv : v ∈ S
    · exact ⟨none, hv⟩
    · exact ⟨leaf v hv, Finset.mem_union_left _ (mem_compAvoid_self hv)⟩
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact ⟨none, hu, hv⟩
    · exact ⟨leaf v hv, Finset.mem_union_right _ hu,
        Finset.mem_union_left _ (mem_compAvoid_self hv)⟩
    · exact ⟨leaf u hu, Finset.mem_union_left _ (mem_compAvoid_self hu),
        Finset.mem_union_right _ hv⟩
    · exact ⟨leaf u hu, Finset.mem_union_left _ (mem_compAvoid_self hu),
        Finset.mem_union_left _ (mem_compAvoid_of_adj (mem_compAvoid_self hu) huv hv)⟩
  · by_cases hv : v ∈ S
    · have : {t | v ∈ W t} = Set.univ := by
        ext t
        rcases t with _ | C
        · simpa [W] using hv
        · simp [W, hv]
      rw [this]
      exact (induceUnivIso T).connected_iff.2 (isTree_starGraph _).connected
    · have : {t | v ∈ W t} = {leaf v hv} := by
        ext t
        rcases t with _ | C
        · simp [W, hv, leaf]
        · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, W, leaf, Option.elim_some,
            Finset.mem_union, hv, or_false]
          obtain ⟨w, hw, hCw⟩ := hcomp C
          constructor
          · intro hvC
            refine congrArg some (Subtype.ext ?_)
            show C.1 = compAvoid G S v
            rw [hCw] at hvC ⊢
            exact (compAvoid_eq_of_mem hvC).symm
          · intro h
            rw [Option.some.inj h]
            exact mem_compAvoid_self hv
      rw [this]
      have : Nonempty ↥({leaf v hv} : Set ι) := ⟨⟨leaf v hv, rfl⟩⟩
      refine Connected.mk fun a b => ?_
      have : a = b := Subtype.ext (a.2.trans b.2.symm)
      rw [this]
  · rcases t with _ | C
    · exact absurd ht (by simpa [W] using hS)
    · exact ⟨none, by simp [T, starGraph_adj], hTadj C, hS⟩
  · obtain ⟨hbig, u, htu, rfl⟩ := hZ
    rcases t with _ | C
    · exact absurd hbig (by simpa [W] using hS)
    · obtain rfl := hTadj C u htu
      obtain ⟨w, hw, hCw⟩ := hcomp C
      refine ⟨w, hw, ?_⟩
      simp only [W, Option.elim_some, Option.elim_none]
      rw [Finset.union_sdiff_right, hCw]
      exact Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_left.2 fun z hz => not_mem_of_mem_compAvoid hz)

end HomIndist
