/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Möbius transform on the subset lattice

For `F : Finset α → ℤ`, `moebius F` is the unique function with
`∑ M ∈ C.powerset, moebius F M = F C` for every `C`. We define it by recursion on cardinality,
`moebius F C = F C - ∑ M ⊊ C, moebius F M`, so that identity holds by construction.

In the expansion of homomorphism counts into an `(r,S)`-line graph, `F C = 1[#C ∈ S]`, and
`moebius F` gives the gadget coefficients of Lemma 5.2 of arXiv:2611.05366v1.
-/

public section

namespace HomIndist

variable {α : Type*} [DecidableEq α]

/-- The Möbius transform of `F` on the subset lattice of `α`. -/
def moebius (F : Finset α → ℤ) (C : Finset α) : ℤ :=
  F C - ∑ M ∈ C.ssubsets.attach, moebius F M.1
termination_by C.card
decreasing_by exact Finset.card_lt_card (Finset.mem_ssubsets.1 M.2)

theorem moebius_eq (F : Finset α → ℤ) (C : Finset α) :
    moebius F C = F C - ∑ M ∈ C.ssubsets, moebius F M := by
  rw [moebius, Finset.sum_attach C.ssubsets (fun M => moebius F M)]

/-- Möbius inversion: summing `moebius F` over the subsets of `C` recovers `F C`. -/
theorem sum_powerset_moebius (F : Finset α → ℤ) (C : Finset α) :
    ∑ M ∈ C.powerset, moebius F M = F C := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self C), moebius_eq]
  exact sub_add_cancel _ _

@[simp] theorem moebius_empty (F : Finset α → ℤ) : moebius F ∅ = F ∅ := by
  rw [moebius_eq]
  simp [Finset.ssubsets]

theorem moebius_singleton (F : Finset α → ℤ) (a : α) :
    moebius F {a} = F {a} - F ∅ := by
  rw [moebius_eq]
  have : ({a} : Finset α).ssubsets = {∅} := by
    ext M
    simp [Finset.mem_ssubsets, Finset.ssubset_singleton_iff]
  simp [this]

end HomIndist
