/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.CFI.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lifts of homomorphisms to CFI graphs

A homomorphism `F → CFI(G, U)` is a homomorphism `φ : F → G` together with a *lift* of `φ`. The
pointwise symmetric difference of two lifts of the same `φ` is again a lift, with the twists adding.
So the lifts of `φ` to a twisted CFI graph are either absent or in bijection with the untwisted
ones. Consequently `hom(F, CFI(G, U)) ≤ hom(F, CFI(G, ∅))`, with equality when every `φ` lifts. If
`|U|` is odd the identity of `G` does not lift (by a parity count of edges), so
`hom(G, CFI(G, U)) < hom(G, CFI(G, ∅))`.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {W : Type*} {F : SimpleGraph W}

/-- Lifts of `φ : F → G` to `CFI(G, U)`. -/
abbrev Lifts (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (F : SimpleGraph W)
    (φ : F →g G) := {ψ : F →g cfiGraph G U // (cfiProj G U).comp ψ = φ}

theorem Lifts.base {U : Finset V} {φ : F →g G} (ψ : Lifts G U F φ) (a : W) :
    (ψ.1 a).1.1 = φ a :=
  congrArg (fun f : F →g G => f a) ψ.2

/-- Homomorphisms into a CFI graph are base homomorphisms with lifts. -/
theorem homCount_cfiGraph [Finite W] (U : Finset V) :
    homCount F (cfiGraph G U) = Nat.card (Σ φ : F →g G, Lifts G U F φ) :=
  Nat.card_congr (Equiv.sigmaFiberEquiv _).symm

/-- The symmetric difference of two CFI vertices over the same base vertex. -/
def xorVert {U₁ U₂ U₃ : Finset V} (x : CFIVert G U₁) (y : CFIVert G U₂) (h : x.1.1 = y.1.1)
    (hpar : ∀ v, cfiParity U₃ v = (cfiParity U₁ v + cfiParity U₂ v) % 2) : CFIVert G U₃ :=
  ⟨(x.1.1, x.1.2 ∆ y.1.2), by
    refine ⟨fun e he => ?_, ?_⟩
    · rcases Finset.mem_symmDiff.1 he with ⟨he, -⟩ | ⟨he, -⟩
      · exact x.2.1 he
      · rw [h]; exact y.2.1 he
    · rw [card_symmDiff_mod_two, hpar, Nat.add_mod, x.2.2, y.2.2, h]⟩

/-- The pointwise symmetric difference of two lifts of `φ`. -/
def liftXor {U₁ U₂ U₃ : Finset V} {φ : F →g G} (ψ : Lifts G U₁ F φ) (χ : Lifts G U₂ F φ)
    (hpar : ∀ v, cfiParity U₃ v = (cfiParity U₁ v + cfiParity U₂ v) % 2) : Lifts G U₃ F φ :=
  ⟨⟨fun a => xorVert (ψ.1 a) (χ.1 a) (by rw [ψ.base, χ.base]) hpar, fun {a b} hab => by
      have h₁ := ψ.1.map_rel hab
      have h₂ := χ.1.map_rel hab
      have ea : (χ.1 a).1.1 = (ψ.1 a).1.1 := by rw [ψ.base, χ.base]
      have eb : (χ.1 b).1.1 = (ψ.1 b).1.1 := by rw [ψ.base, χ.base]
      refine ⟨h₁.1, ?_⟩
      have h₂' := h₂.2
      rw [ea, eb] at h₂'
      simp only [xorVert, Finset.mem_symmDiff]
      rw [h₁.2, h₂']⟩, by
    ext a
    exact ψ.base a⟩

/-- The untwisted lift `(φ a, ∅)`. -/
def zeroLift (φ : F →g G) : Lifts G ∅ F φ :=
  ⟨⟨fun a => ⟨(φ a, ∅), Finset.empty_subset _, by simp [cfiParity]⟩,
    fun hab => ⟨φ.map_rel hab, Iff.rfl⟩⟩, rfl⟩

omit [Fintype V] in
theorem cfiParity_self (U : Finset V) (v : V) :
    cfiParity (∅ : Finset V) v = (cfiParity U v + cfiParity U v) % 2 := by
  unfold cfiParity; by_cases h : v ∈ U <;> simp [h]

omit [Fintype V] in
theorem cfiParity_empty_add (U : Finset V) (v : V) :
    cfiParity U v = (cfiParity (∅ : Finset V) v + cfiParity U v) % 2 := by
  unfold cfiParity; by_cases h : v ∈ U <;> simp [h]

/-- A twisted lift identifies the twisted lifts with the untwisted ones. -/
def liftsEquiv {U : Finset V} {φ : F →g G} (ψ₀ : Lifts G U F φ) :
    Lifts G ∅ F φ ≃ Lifts G U F φ where
  toFun ψ := liftXor ψ ψ₀ (cfiParity_empty_add U)
  invFun χ := liftXor χ ψ₀ (cfiParity_self U)
  left_inv ψ := by
    apply Subtype.ext; apply RelHom.ext; intro a; apply Subtype.ext
    show ((ψ.1 a).1.1, ((ψ.1 a).1.2 ∆ (ψ₀.1 a).1.2) ∆ (ψ₀.1 a).1.2) = (ψ.1 a).1
    rw [symmDiff_symmDiff_cancel_right]
  right_inv χ := by
    apply Subtype.ext; apply RelHom.ext; intro a; apply Subtype.ext
    show ((χ.1 a).1.1, ((χ.1 a).1.2 ∆ (ψ₀.1 a).1.2) ∆ (ψ₀.1 a).1.2) = (χ.1 a).1
    rw [symmDiff_symmDiff_cancel_right]

theorem card_lifts_le (U : Finset V) (φ : F →g G) :
    Nat.card (Lifts G U F φ) ≤ Nat.card (Lifts G ∅ F φ) := by
  rcases isEmpty_or_nonempty (Lifts G U F φ) with h | h
  · simp
  · obtain ⟨ψ₀⟩ := h
    rw [Nat.card_congr (liftsEquiv ψ₀)]

theorem card_lifts_eq {U : Finset V} {φ : F →g G} (ψ₀ : Lifts G U F φ) :
    Nat.card (Lifts G U F φ) = Nat.card (Lifts G ∅ F φ) :=
  (Nat.card_congr (liftsEquiv ψ₀)).symm

theorem homCount_cfiGraph_eq_sum [Finite W] (U : Finset V) [Fintype (F →g G)] :
    homCount F (cfiGraph G U) = ∑ φ : F →g G, Nat.card (Lifts G U F φ) := by
  rw [homCount_cfiGraph, Nat.card_sigma]

/-- Twisting does not increase homomorphism counts. -/
theorem homCount_cfiGraph_le [Finite W] (U : Finset V) :
    homCount F (cfiGraph G U) ≤ homCount F (cfiGraph G ∅) := by
  classical
  have := Fintype.ofFinite (F →g G)
  rw [homCount_cfiGraph_eq_sum, homCount_cfiGraph_eq_sum]
  exact Finset.sum_le_sum fun φ _ => card_lifts_le U φ

/-- If every homomorphism to `G` lifts to `CFI(G, U)`, twisting does not change hom counts. -/
theorem homCount_cfiGraph_eq [Finite W] (U : Finset V) (h : ∀ φ : F →g G, Nonempty (Lifts G U F φ)) :
    homCount F (cfiGraph G U) = homCount F (cfiGraph G ∅) := by
  classical
  have := Fintype.ofFinite (F →g G)
  rw [homCount_cfiGraph_eq_sum, homCount_cfiGraph_eq_sum]
  exact Finset.sum_congr rfl fun φ _ => card_lifts_eq (h φ).some

/-- If `|U|` is odd, the identity of `G` has no lift to `CFI(G, U)`: a lift `S` of the identity
agrees on both ends of every edge, so `∑ v, |S v|` is even, but it is `≡ |U|` modulo `2`. -/
theorem isEmpty_lifts_id {U : Finset V} (hU : U.card % 2 = 1) :
    IsEmpty (Lifts G U G (Hom.id : G →g G)) := by
  classical
  refine ⟨fun ψ => ?_⟩
  let S : V → Finset (Sym2 V) := fun v => (ψ.1 v).1.2
  have hbase : ∀ v, (ψ.1 v).1.1 = v := fun v => ψ.base v
  -- the parity of the total is that of `|U|`
  have h₁ : (∑ v, (S v).card) % 2 = U.card % 2 := by
    have hpar : ∀ v, (S v).card % 2 = cfiParity U v := fun v => by
      have := (ψ.1 v).2.2
      rwa [hbase] at this
    rw [Finset.sum_nat_mod]
    simp only [hpar, cfiParity]
    rw [Finset.sum_boole, show (Finset.univ.filter (· ∈ U)) = U by ext; simp]
    simp
  -- but double counting over edges shows it is even
  have hsub : ∀ v, S v ⊆ G.edgeFinset.filter (v ∈ ·) := fun v => by
    have := (ψ.1 v).2.1
    rwa [hbase] at this
  have h₂ : ∑ v, (S v).card = ∑ e ∈ G.edgeFinset, ∑ v, (if e ∈ S v then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(Finset.mem_filter.1 (hsub v h)).1, h⟩, fun h => h.2⟩
  have h₃ : (∑ e ∈ G.edgeFinset, ∑ v, (if e ∈ S v then 1 else 0)) % 2 = 0 := by
    rw [Finset.sum_nat_mod]
    suffices hz : ∀ e ∈ G.edgeFinset, (∑ v, (if e ∈ S v then 1 else 0)) % 2 = 0 by
      rw [Finset.sum_eq_zero hz, Nat.zero_mod]
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
    have hxy : G.Adj x y := mem_edgeFinset.1 he
    have hadj := (ψ.1.map_rel hxy).2
    rw [hbase, hbase] at hadj
    rw [Fintype.sum_eq_add x y (G.ne_of_adj hxy)]
    · by_cases hx : s(x, y) ∈ S x
      · have hy : s(x, y) ∈ S y := hadj.1 hx
        simp [hx, hy]
      · have hy : s(x, y) ∉ S y := fun h => hx (hadj.2 h)
        simp [hx, hy]
    · rintro v ⟨hvx, hvy⟩
      refine ite_eq_right_iff.2 fun hv => ?_
      exfalso
      have := (Finset.mem_filter.1 (hsub v hv)).2
      rcases Sym2.mem_iff.1 this with h | h
      · exact hvx h
      · exact hvy h
  rw [h₂, h₃] at h₁
  omega

/-- If `|U|` is odd, `hom(G, CFI(G, U)) < hom(G, CFI(G, ∅))`. -/
theorem homCount_cfiGraph_lt {U : Finset V} (hU : U.card % 2 = 1) :
    homCount G (cfiGraph G U) < homCount G (cfiGraph G ∅) := by
  classical
  have := Fintype.ofFinite (G →g G)
  rw [homCount_cfiGraph_eq_sum, homCount_cfiGraph_eq_sum]
  refine Finset.sum_lt_sum (fun φ _ => card_lifts_le U φ) ⟨Hom.id, Finset.mem_univ _, ?_⟩
  have := isEmpty_lifts_id (G := G) hU
  rw [Nat.card_of_isEmpty]
  exact Nat.card_pos_iff.2 ⟨⟨zeroLift _⟩, inferInstance⟩

end HomIndist
