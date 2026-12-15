/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card

/-!
# Havens

A haven of order `k + 2` is a robber's strategy against `k + 1` cops: to every set `X` of at most
`k + 1` vertices it assigns a nonempty connected region `β(X)` avoiding `X`, with `β(Y) ⊆ β(X)`
whenever `X ⊆ Y`. (Seymour and Thomas also ask that `β(X)` be a whole component of `G - X`; the
weaker form here is all that the CFI argument uses, and every haven in their sense is one.) By
the Seymour–Thomas duality theorem, a graph of treewidth greater than `k` has such a haven.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph

/-- A haven of order `k + 2` in `G`: a robber's strategy against `k + 1` cops. -/
structure Haven {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- The region assigned to the cop positions `X`. -/
  region : Finset V → Set V
  connected : ∀ X : Finset V, X.card ≤ k + 1 → (G.induce (region X)).Connected
  disjoint : ∀ X : Finset V, X.card ≤ k + 1 → ∀ v ∈ region X, v ∉ X
  mono : ∀ X Y : Finset V, X ⊆ Y → Y.card ≤ k + 1 → region Y ⊆ region X

theorem Haven.nonempty {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : Haven G k) {X : Finset V}
    (hX : X.card ≤ k + 1) : (h.region X).Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := (h.connected X hX).nonempty
  exact ⟨v, hv⟩

end HomIndist
