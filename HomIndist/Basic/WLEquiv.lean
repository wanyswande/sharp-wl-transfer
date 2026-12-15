/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.WLEquiv
public import HomIndist.Basic.HomCount
public import HomIndist.Basic.Treewidth

/-!
# Basic API for Weisfeiler–Leman equivalence

`WLEquiv k` is an equivalence relation, it gets finer as `k` grows (the remark after
Definition 1.2 of arXiv:2611.05366v1), and it is invariant under isomorphism.
-/

public section

namespace HomIndist

open SimpleGraph

variable {V₁ V₂ V₃ W : Type*} [Finite V₁] [Finite V₂] [Finite V₃] [Finite W]

theorem WLEquiv.refl (k : ℕ) (H : SimpleGraph V₁) : WLEquiv k H H :=
  fun _ _ _ => rfl

theorem WLEquiv.symm {k : ℕ} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (h : WLEquiv k H₁ H₂) : WLEquiv k H₂ H₁ :=
  fun m G hG => (h m G hG).symm

theorem WLEquiv.trans {k : ℕ} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} {H₃ : SimpleGraph V₃}
    (h₁₂ : WLEquiv k H₁ H₂) (h₂₃ : WLEquiv k H₂ H₃) : WLEquiv k H₁ H₃ :=
  fun m G hG => (h₁₂ m G hG).trans (h₂₃ m G hG)

/-- WL equivalence gets finer as `k` grows (arXiv:2611.05366v1, remark after Definition 1.2). -/
theorem WLEquiv.mono {k k' : ℕ} (hk : k ≤ k') {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (h : WLEquiv k' H₁ H₂) : WLEquiv k H₁ H₂ :=
  fun m G hG => h m G (hG.mono hk)

/-- Isomorphic graphs are WL-equivalent at every level. -/
theorem WLEquiv.of_iso (k : ℕ) {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) :
    WLEquiv k H₁ H₂ :=
  fun _ G _ => homCount_congr_right G e

theorem wlEquiv_congr_right {k : ℕ} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {H₂' : SimpleGraph W} (e : H₂ ≃g H₂') : WLEquiv k H₁ H₂ ↔ WLEquiv k H₁ H₂' :=
  ⟨fun h => h.trans (WLEquiv.of_iso k e), fun h => h.trans (WLEquiv.of_iso k e.symm)⟩

theorem wlEquiv_congr_left {k : ℕ} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {H₁' : SimpleGraph W} (e : H₁ ≃g H₁') : WLEquiv k H₁ H₂ ↔ WLEquiv k H₁' H₂ :=
  ⟨fun h => (WLEquiv.of_iso k e.symm).trans h, fun h => (WLEquiv.of_iso k e).trans h⟩

end HomIndist
