/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Dedekind's independence of multiplicative functions

Let `mul` be any binary operation on `X`. Functions `f i : X → ℤ` that are multiplicative
(`f i (mul x y) = f i x * f i y`), not identically zero and pairwise distinct are linearly
independent. This is Dedekind's lemma on characters, proved by the usual minimal-relation argument.

The corollary `sum_filter_eq_zero_of_dedekind` drops distinctness: in any linear relation among
multiplicative, nonvanishing functions, the coefficients of the functions equal to a given one sum to
zero.
-/

public section

namespace HomIndist

variable {X ι : Type*} (mul : X → X → X) (f : ι → X → ℤ)

/-- Dedekind's lemma for integer-valued multiplicative functions. -/
theorem dedekind (s : Finset ι) (hmul : ∀ i ∈ s, ∀ x y, f i (mul x y) = f i x * f i y)
    (hnz : ∀ i ∈ s, ∃ x, f i x ≠ 0) (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ f j)
    (c : ι → ℤ) (hsum : ∀ x, ∑ i ∈ s, c i * f i x = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | insert a s ha ih =>
    have hmul' : ∀ i ∈ s, ∀ x y, f i (mul x y) = f i x * f i y :=
      fun i hi => hmul i (Finset.mem_insert_of_mem hi)
    have hnz' : ∀ i ∈ s, ∃ x, f i x ≠ 0 := fun i hi => hnz i (Finset.mem_insert_of_mem hi)
    have hdist' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ f j := fun i hi j hj =>
      hdist i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    -- first, every coefficient on `s` vanishes
    have hs : ∀ j ∈ s, c j = 0 := by
      intro j hj
      have hne : f a ≠ f j := hdist a (Finset.mem_insert_self a s) j
        (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, f a x₀ ≠ f j x₀ := by
        by_contra h
        push Not at h
        exact hne (funext h)
      have key : ∀ y, ∑ i ∈ s, (c i * (f i x₀ - f a x₀)) * f i y = 0 := by
        intro y
        have h₁ := hsum (mul x₀ y)
        have h₂ := hsum y
        rw [Finset.sum_insert ha] at h₁ h₂
        have h₁' : c a * (f a x₀ * f a y) +
            ∑ i ∈ s, c i * (f i x₀ * f i y) = 0 := by
          rw [hmul a (Finset.mem_insert_self a s)] at h₁
          rw [← h₁]
          congr 1
          exact Finset.sum_congr rfl fun i hi => by rw [hmul' i hi]
        have e₁ : ∑ i ∈ s, (c i * (f i x₀ - f a x₀)) * f i y =
            ∑ i ∈ s, c i * (f i x₀ * f i y) - f a x₀ * ∑ i ∈ s, c i * f i y := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e₁]
        linear_combination h₁' - f a x₀ * h₂
      have := ih hmul' hnz' hdist' _ key j hj
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) (Ne.symm hx₀)
    -- then the coefficient of `a` vanishes
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · obtain ⟨x, hx⟩ := hnz i (Finset.mem_insert_self i s)
      have h := hsum x
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun j hj => by rw [hs j hj, zero_mul]),
        add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right hx
    · exact hs i hi

open scoped Classical in
/-- In any linear relation among multiplicative, nonvanishing functions, the coefficients of the
functions equal to `φ` sum to zero. -/
theorem sum_filter_eq_zero_of_dedekind (s : Finset ι)
    (hmul : ∀ i ∈ s, ∀ x y, f i (mul x y) = f i x * f i y) (hnz : ∀ i ∈ s, ∃ x, f i x ≠ 0)
    (d : ι → ℤ) (hsum : ∀ x, ∑ i ∈ s, d i * f i x = 0) (φ : X → ℤ) :
    ∑ i ∈ s.filter (fun i => f i = φ), d i = 0 := by
  classical
  let F := s.image f
  let C : (X → ℤ) → ℤ := fun ψ => ∑ i ∈ s.filter (fun i => f i = ψ), d i
  have hrel : ∀ x, ∑ ψ ∈ F, C ψ * ψ x = 0 := by
    intro x
    rw [← hsum x]
    simp only [C, F, Finset.sum_mul]
    rw [Finset.sum_image' (fun i => d i * f i x)]
    intro i hi
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  have hzero := dedekind mul id F
    (fun ψ hψ x y => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
      exact hmul i hi x y)
    (fun ψ hψ => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
      exact hnz i hi)
    (fun _ _ _ _ h => h) C hrel
  by_cases hφ : φ ∈ F
  · exact hzero φ hφ
  · apply Finset.sum_eq_zero
    intro i hi
    exact absurd (Finset.mem_image.2 ⟨i, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩)
      hφ

end HomIndist
