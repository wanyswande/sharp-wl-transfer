/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.HomCount
public import Mathlib.Logic.Equiv.Sum

/-!
# Homomorphism counts into twin blow-ups

If `π : W' → W` has fibres of size `c` and `H'.Adj a b ↔ H.Adj (π a) (π b)`, then `H'` replaces
every vertex of `H` by `c` non-adjacent twins, and `hom(G, H') = c ^ |V(G)| * hom(G, H)`. This is the
duplication-factor argument of Lemma 4.4 (and Lemma 5.6) of arXiv:2611.05366v1, stated without the
isolated-vertex restriction: the twins here are exactly the fibres of `π`.
-/

public section

namespace HomIndist

open SimpleGraph

variable {V W W' : Type*} [Fintype V] [Finite W] [Finite W'] {G : SimpleGraph V}
  {H : SimpleGraph W} {H' : SimpleGraph W'} {π : W' → W}

/-- Composing with `π` is a homomorphism-level projection. -/
def projHom (hadj : ∀ a b, H'.Adj a b ↔ H.Adj (π a) (π b)) (φ : G →g H') : G →g H where
  toFun v := π (φ v)
  map_rel' h := (hadj _ _).1 (φ.map_rel h)

/-- The homomorphisms over a fixed `f` are independent choices of a twin above each `f v`. -/
def fiberEquiv (hadj : ∀ a b, H'.Adj a b ↔ H.Adj (π a) (π b)) (f : G →g H) :
    {φ : G →g H' // projHom hadj φ = f} ≃ ∀ v, {w' // π w' = f v} where
  toFun φ v := ⟨φ.1 v, congrArg (fun g : G →g H => g v) φ.2⟩
  invFun s := ⟨⟨fun v => (s v).1, fun {u v} h => by
      rw [hadj, (s u).2, (s v).2]; exact f.map_rel h⟩, by ext v; exact (s v).2⟩
  left_inv φ := by ext v; rfl
  right_inv s := by funext v; rfl

theorem homCount_twins (hadj : ∀ a b, H'.Adj a b ↔ H.Adj (π a) (π b)) (c : ℕ)
    (hfib : ∀ w, Nat.card {w' // π w' = w} = c) :
    homCount G H' = c ^ Fintype.card V * homCount G H := by
  classical
  have : Fintype (G →g H) := Fintype.ofFinite _
  have hsig := Nat.card_congr (Equiv.sigmaFiberEquiv (projHom (G := G) hadj)).symm
  rw [homCount, homCount, hsig, Nat.card_sigma]
  have hconst : ∀ f : G →g H, Nat.card {φ : G →g H' // projHom hadj φ = f} = c ^ Fintype.card V := by
    intro f
    rw [Nat.card_congr (fiberEquiv hadj f), Nat.card_pi]
    simp [hfib]
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

end HomIndist
