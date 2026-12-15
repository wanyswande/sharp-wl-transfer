/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Basic.HomCount
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith

/-!
# Homomorphism counts and complete graphs

Homomorphisms out of a complete graph into a loopless graph are injective, so
`hom(K_n, K_N) = N (N-1) ⋯ (N-n+1)`, and `hom(F, K_N)` is at least that descending factorial with
`n = |V(F)|`. From these counts: a graph whose homomorphism counts into every finite graph agree with
those of `K_n` is isomorphic to `K_n`. This is the special case of Lovász's theorem that the lower
bound of Theorem 1.3 of arXiv:2611.05366v1 needs.
-/

public section

namespace HomIndist

open SimpleGraph

variable {V W : Type*}

/-- A homomorphism out of a complete graph into a simple graph is injective. -/
theorem injective_of_hom_top {F : SimpleGraph W} (φ : (⊤ : SimpleGraph V) →g F) :
    Function.Injective φ := by
  intro a b h
  by_contra hne
  have := φ.map_rel ((top_adj _ _).2 hne)
  rw [h] at this
  exact F.loopless.irrefl _ this

/-- Homomorphisms between complete graphs are the injective maps. -/
def homTopEquivEmbedding (V W : Type*) :
    ((⊤ : SimpleGraph V) →g (⊤ : SimpleGraph W)) ≃ (V ↪ W) where
  toFun φ := ⟨φ, injective_of_hom_top φ⟩
  invFun e := ⟨e, fun {_ _} h => (top_adj _ _).2 (e.injective.ne ((top_adj _ _).1 h))⟩
  left_inv φ := by ext; rfl
  right_inv e := by ext; rfl

/-- `hom(K_n, K_N) = N (N-1) ⋯ (N-n+1)`. -/
theorem homCount_top_top (n N : ℕ) :
    homCount (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin N)) = N.descFactorial n := by
  classical
  rw [homCount, Nat.card_congr (homTopEquivEmbedding _ _), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Every injective map into a complete graph is a homomorphism, so
`hom(F, K_N) ≥ N (N-1) ⋯ (N - |V(F)| + 1)`. -/
theorem descFactorial_le_homCount_top [Fintype V] (F : SimpleGraph V) (N : ℕ) :
    N.descFactorial (Fintype.card V) ≤ homCount F (⊤ : SimpleGraph (Fin N)) := by
  classical
  have hinj : Function.Injective fun e : V ↪ Fin N =>
      (⟨e, fun {_ _} h => (top_adj _ _).2 (e.injective.ne (F.ne_of_adj h))⟩ : F →g ⊤) := by
    intro e₁ e₂ h
    ext v
    exact congrArg (fun φ : F →g (⊤ : SimpleGraph (Fin N)) => (φ v : ℕ)) h
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card (α := V ↪ Fin N), Fintype.card_embedding_eq,
    Fintype.card_fin] at this

/-- If `hom(F, X) = hom(K_n, X)` for every finite graph `X`, then `F ≅ K_n`. -/
theorem nonempty_iso_top_of_homCount_eq {V : Type} [Fintype V] (F : SimpleGraph V) (n : ℕ)
    (h : ∀ (N : ℕ) (X : SimpleGraph (Fin N)),
      homCount F X = homCount (⊤ : SimpleGraph (Fin n)) X) :
    Nonempty (F ≃g (⊤ : SimpleGraph (Fin n))) := by
  classical
  set c := Fintype.card V with hc
  -- `F` has at most `n` vertices: compare homomorphism counts into `K_{c+1}`
  have hle : c ≤ n := by
    by_contra hlt
    push Not at hlt
    have h₁ := descFactorial_le_homCount_top F (c + 1)
    rw [h (c + 1) ⊤, homCount_top_top] at h₁
    have e₁ := Nat.factorial_mul_descFactorial (show c ≤ c + 1 by omega)
    have e₂ := Nat.factorial_mul_descFactorial (show n ≤ c + 1 by omega)
    rw [show c + 1 - c = 1 by omega, Nat.factorial_one, one_mul] at e₁
    have h₂ : 2 ≤ (c + 1 - n).factorial :=
      (Nat.factorial_le (show 2 ≤ c + 1 - n by omega)).trans' (by decide)
    have hpos : 0 < (c + 1).descFactorial n := Nat.descFactorial_pos.2 (by omega)
    nlinarith
  -- relabel `F` by `Fin c`; then `K_n` maps into it
  let e := Fintype.equivFin V
  let φF : F ≃g F.map e.toEmbedding := Iso.map e F
  have hpos : 0 < homCount F (F.map e.toEmbedding) :=
    Nat.card_pos_iff.2 ⟨⟨φF.toHom⟩, inferInstance⟩
  rw [h c (F.map e.toEmbedding)] at hpos
  obtain ⟨ψ⟩ := (Nat.card_pos_iff.1 hpos).1
  have hψ := injective_of_hom_top ψ
  have hge : n ≤ c := by simpa using Fintype.card_le_of_injective _ hψ
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).2 ⟨hψ, by simp; omega⟩
  let iso : (⊤ : SimpleGraph (Fin n)) ≃g F.map e.toEmbedding :=
    { toEquiv := Equiv.ofBijective ψ hbij
      map_rel_iff' := fun {a b} => by
        refine ⟨fun hab => (top_adj _ _).2 fun hab' => ?_, fun hab => ψ.map_rel hab⟩
        rw [hab'] at hab
        exact (F.map e.toEmbedding).loopless.irrefl _ hab }
  exact ⟨φF.trans iso.symm⟩

end HomIndist
