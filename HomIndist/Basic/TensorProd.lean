/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Basic.WLEquiv

/-!
# The tensor product of graphs

`tensorProd H X` has vertex set `W × U`, with `(a, x) ~ (b, y)` iff `a ~ b` and `x ~ y`. Homomorphism
counts are multiplicative in it, `hom(F, H ⊗ X) = hom(F, H) * hom(F, X)`, so WL equivalence passes to
tensor products with any fixed graph.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph

variable {V W U W' : Type*}

/-- The tensor (categorical) product of two graphs. -/
def tensorProd (H : SimpleGraph W) (X : SimpleGraph U) : SimpleGraph (W × U) where
  Adj a b := H.Adj a.1 b.1 ∧ X.Adj a.2 b.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := H.loopless.irrefl _ h.1

/-- A homomorphism into a tensor product is a pair of homomorphisms. -/
def homTensorEquiv (F : SimpleGraph V) (H : SimpleGraph W) (X : SimpleGraph U) :
    (F →g tensorProd H X) ≃ (F →g H) × (F →g X) where
  toFun φ := (⟨fun v => (φ v).1, fun h => (φ.map_rel h).1⟩,
    ⟨fun v => (φ v).2, fun h => (φ.map_rel h).2⟩)
  invFun p := ⟨fun v => (p.1 v, p.2 v), fun h => ⟨p.1.map_rel h, p.2.map_rel h⟩⟩
  left_inv φ := by ext <;> rfl
  right_inv p := by ext <;> rfl

variable [Finite V] [Finite W] [Finite U] [Finite W']

theorem homCount_tensorProd (F : SimpleGraph V) (H : SimpleGraph W) (X : SimpleGraph U) :
    homCount F (tensorProd H X) = homCount F H * homCount F X := by
  rw [homCount, Nat.card_congr (homTensorEquiv F H X), Nat.card_prod]
  rfl

/-- WL equivalence passes to tensor products with a fixed graph. -/
theorem WLEquiv.tensorProd {k : ℕ} {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'}
    (h : WLEquiv k H₁ H₂) (X : SimpleGraph U) :
    WLEquiv k (HomIndist.tensorProd H₁ X) (HomIndist.tensorProd H₂ X) := by
  intro m G hG
  rw [homCount_tensorProd, homCount_tensorProd, h m G hG]

end HomIndist
