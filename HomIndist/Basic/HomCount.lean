/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.HomCount

/-!
# Basic API for homomorphism counts

Homomorphism counts are invariant under graph isomorphism in either argument.
-/

public section

namespace HomIndist

open SimpleGraph

variable {V V' W W' : Type*} [Finite V] [Finite V'] [Finite W] [Finite W']

/-- Precomposition with an isomorphism is a bijection between homomorphism types. -/
def homEquivOfIsoLeft {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    (H : SimpleGraph W) : (G →g H) ≃ (G' →g H) where
  toFun f := f.comp e.symm.toHom
  invFun f := f.comp e.toHom
  left_inv f := by ext v; simp
  right_inv f := by ext v; simp

/-- Postcomposition with an isomorphism is a bijection between homomorphism types. -/
def homEquivOfIsoRight (G : SimpleGraph V) {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') : (G →g H) ≃ (G →g H') where
  toFun f := e.toHom.comp f
  invFun f := e.symm.toHom.comp f
  left_inv f := by ext v; simp
  right_inv f := by ext v; simp

theorem homCount_congr_left {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    (H : SimpleGraph W) : homCount G H = homCount G' H :=
  Nat.card_congr (homEquivOfIsoLeft e H)

theorem homCount_congr_right (G : SimpleGraph V) {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') : homCount G H = homCount G H' :=
  Nat.card_congr (homEquivOfIsoRight G e)

end HomIndist
