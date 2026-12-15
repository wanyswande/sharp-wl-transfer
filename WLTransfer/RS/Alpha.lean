/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.Expansion.Identity
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The gadget coefficients `α_t`

The Möbius transform of `C ↦ 1[#C ∈ S]` depends only on `#C`: it is
`α_{#C}`, where `α_t = ∑_{s ∈ S, s ≤ t} (-1)^(t-s) (t choose s)` (Lemma 5.2 of arXiv:2611.05366v1).
The proof is the adjacency-recovery identity `∑_t (j choose t) α_t = 1[j ∈ S]` (Corollary 5.3).
-/

public section

namespace WLTransfer

open HomIndist Finset

/-- `α_t = ∑_{s ∈ S, s ≤ t} (-1)^(t-s) (t choose s)`. -/
@[expose] def rsAlpha (S : Finset ℕ) (t : ℕ) : ℤ :=
  ∑ s ∈ S with s ≤ t, (-1 : ℤ) ^ (t - s) * (t.choose s : ℤ)

/-- `∑_{t ≤ j} (j choose t) (-1)^(t-s) (t choose s) = 1[s = j]` for `s ≤ j`. -/
theorem sum_choose_mul_choose_alt {s j : ℕ} (hs : s ≤ j) :
    ∑ t ∈ range (j + 1), (if s ≤ t then (j.choose t : ℤ) * ((-1) ^ (t - s) * (t.choose s : ℤ))
      else 0) = if s = j then 1 else 0 := by
  rw [← sum_filter, show (range (j + 1)).filter (s ≤ ·) = Ico s (j + 1) by
    ext t; simp only [mem_filter, mem_range, mem_Ico]; omega, sum_Ico_eq_sum_range]
  have h : ∀ u ∈ range (j + 1 - s), (j.choose (s + u) : ℤ) * ((-1) ^ (s + u - s) *
      ((s + u).choose s : ℤ)) = (j.choose s : ℤ) * ((-1) ^ u * ((j - s).choose u : ℤ)) := by
    intro u _
    have hc := Nat.choose_mul (n := j) (k := s + u) (s := s) (by omega)
    rw [show s + u - s = u by omega] at hc ⊢
    have hc' : ((j.choose (s + u) * (s + u).choose s : ℕ) : ℤ) =
        ((j.choose s * (j - s).choose u : ℕ) : ℤ) := by rw [hc]
    push_cast at hc'
    linear_combination (-1 : ℤ) ^ u * hc'
  rw [sum_congr rfl h, ← mul_sum, show j + 1 - s = j - s + 1 by omega,
    Int.alternating_sum_range_choose]
  by_cases hsj : s = j
  · subst hsj; simp
  · have hjs : j - s ≠ 0 := by omega
    simp only [hjs, hsj, ite_false, mul_zero]

/-- Adjacency recovery (Corollary 5.3): `∑_t (j choose t) α_t = 1[j ∈ S]`. -/
theorem sum_choose_mul_rsAlpha (S : Finset ℕ) (j : ℕ) :
    ∑ t ∈ range (j + 1), (j.choose t : ℤ) * rsAlpha S t = if j ∈ S then 1 else 0 := by
  unfold rsAlpha
  simp_rw [mul_sum, sum_filter]
  rw [sum_comm]
  have h : ∀ s ∈ S, ∑ t ∈ range (j + 1),
      (if s ≤ t then (j.choose t : ℤ) * ((-1) ^ (t - s) * (t.choose s : ℤ)) else 0) =
      if s = j then 1 else 0 := by
    intro s _
    by_cases hs : s ≤ j
    · exact sum_choose_mul_choose_alt hs
    · have hsj : s ≠ j := by omega
      simp only [hsj, ite_false]
      exact sum_eq_zero fun t ht => by
        have : ¬ s ≤ t := by simp only [mem_range] at ht; omega
        simp only [this, ite_false]
  rw [sum_congr rfl h, sum_ite_eq']

/-- The Möbius coefficient of an identification set `C` is `α_{#C}` (Lemma 5.2). -/
theorem moebius_indS {r : ℕ} (S : Finset ℕ) (C : Finset (Fin r × Fin r)) :
    moebius (indS S) C = rsAlpha S C.card := by
  induction h : C.card using Nat.strong_induction_on generalizing C with
  | _ j ih =>
    rw [moebius_eq]
    have hss : ∑ M ∈ C.ssubsets, moebius (indS S) M = ∑ M ∈ C.ssubsets, rsAlpha S M.card :=
      sum_congr rfl fun M hM => ih _ (h ▸ card_lt_card (mem_ssubsets.1 hM)) M rfl
    have hall : ∑ M ∈ C.powerset, rsAlpha S M.card = if j ∈ S then 1 else 0 := by
      rw [sum_powerset_apply_card, h, ← sum_choose_mul_rsAlpha S j]
      simp
    have hsplit : ∑ M ∈ C.ssubsets, rsAlpha S M.card + rsAlpha S C.card =
        ∑ M ∈ C.powerset, rsAlpha S M.card := by
      rw [show C.ssubsets = C.powerset.erase C from rfl]
      exact sum_erase_add _ _ (mem_powerset_self C)
    rw [hss, indS, h]
    rw [h] at hsplit
    linarith [hsplit, hall]

end WLTransfer
