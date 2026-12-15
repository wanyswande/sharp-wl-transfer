/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.LowerBound.Main
public import HomIndist.Closedness.Treewidth
import Mathlib.Tactic.Ring

/-!
# Lower bounds for `(r,S)`-line graphs from a witness graph

Let `G` have treewidth at most `k`, and suppose that in the gadget expansion of
`hom(G, Λ_{r,S}(·))` the assignments `g` whose expansion is isomorphic to `K_N` have nonzero total
coefficient `∑ ∏_e μ_S(g e)`. If `N ≥ t + 2`, then `WL(t)` equivalence does not transfer to
`WL(k)` equivalence of `(r,S)`-line graphs.

The proof is the argument of `WLTransfer.not_wlTransfer_two_mul` (Theorem 1.3), for an arbitrary
witness: if the transfer held, then `hom(G, Λ_{r,S}(·))` would be `WL(t)`-invariant; expanding it
for `H_i ⊗ X` and applying Dedekind's lemma shows that `hom(K_N, ·)` would be `WL(t)`-invariant,
contradicting Neuen's theorem for `K_N`, whose treewidth `N - 1` exceeds `t`. This is the step
`thm:hdc` applied to `(Γ, β(G, ·))` in the proofs of Corollary 5.15 and Corollary 5.24 of
arXiv:2611.05366v1.
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist

open scoped Classical in
/-- The total coefficient of the assignments `g` whose gadget expansion is isomorphic to `K_N`. -/
@[expose] noncomputable def coeffTop {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (r : ℕ) (S : Finset ℕ) (N : ℕ) : ℤ :=
  ∑ g ∈ (Finset.univ : Finset (OEdge G → Finset (Fin r × Fin r))).filter
      (fun g => GexLoopless G g ∧ Nonempty (gexGraph G g ≃g (⊤ : SimpleGraph (Fin N)))),
    ∏ e, moebius (indS S) (g e)

/-- A witness graph `G` of treewidth at most `k` whose expansion contains `K_N`, `N ≥ t + 2`, with
nonzero total coefficient, gives `H₁ ≡_{WL(t)} H₂` with `Λ_{r,S}(H₁) ≢_{WL(k)} Λ_{r,S}(H₂)`. -/
theorem exists_not_wlEquiv_rsLineGraph_of_coeffTop_ne_zero {V : Type} [Fintype V] [LinearOrder V]
    {r k t N : ℕ} {S : Finset ℕ} (hrS : r ∉ S) (G : SimpleGraph V) (hG : TreewidthLE G k)
    (hN : t + 2 ≤ N) (hc : coeffTop G r S N ≠ 0) :
    ∃ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv t H₁ H₂ ∧ ¬ WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂) := by
  classical
  by_contra htr
  simp only [not_exists, not_and, not_not] at htr
  -- Neuen's pair for `K_N` at level `t`
  obtain ⟨n₁, n₂, H₁, H₂, hH, hne⟩ :=
    exists_wlEquiv_homCount_ne_of_not_treewidthLE' (⊤ : SimpleGraph (Fin N))
      (not_treewidthLE_top hN)
  have htwG' : TreewidthLE (toFinGraph G).2 k := (treewidthLE_congr (Iso.map _ _) k).1 hG
  obtain ⟨s, hs⟩ : ∃ s : Finset (OEdge G → Finset (Fin r × Fin r)),
      s = (Finset.univ : Finset (OEdge G → Finset (Fin r × Fin r))).filter (GexLoopless G ·) :=
    ⟨_, rfl⟩
  let f : (OEdge G → Finset (Fin r × Fin r)) → FinGraph → ℤ :=
    fun g x => (homCount (gexGraph G g) x.2 : ℤ)
  let d : (OEdge G → Finset (Fin r × Fin r)) → ℤ := fun g =>
    (∏ e, moebius (indS S) (g e)) *
      ((homCount (gexGraph G g) H₁ : ℤ) - homCount (gexGraph G g) H₂)
  have hsum : ∀ x, ∑ g ∈ s, d g * f g x = 0 := by
    intro x
    let T₁ := (toFinGraph (tensorProd H₁ x.2)).2
    let T₂ := (toFinGraph (tensorProd H₂ x.2)).2
    have hT : WLEquiv t T₁ T₂ :=
      (wlEquiv_congr_left (Iso.map _ _)).1 ((wlEquiv_congr_right (Iso.map _ _)).1
        (hH.tensorProd x.2))
    have hG₀ := htr _ _ T₁ T₂ hT _ _ htwG'
    have hG₂ : homCount G (rsLineGraph r S T₁) = homCount G (rsLineGraph r S T₂) := by
      have e : ∀ {W : Type} [Finite W] (X : SimpleGraph W),
          homCount G X = homCount (toFinGraph G).2 X :=
        fun X => homCount_congr_left (Iso.map (Fintype.equivFin V) G) X
      exact (e _).trans (hG₀.trans (e _).symm)
    have e₁ := expansion (H := T₁) hrS G
    have e₂ := expansion (H := T₂) hrS G
    rw [hG₂] at e₁
    have hS := e₁.symm.trans e₂
    have hsplit : ∑ g ∈ s, d g * f g x =
        ∑ g : OEdge G → Finset (Fin r × Fin r),
          ((∏ e, moebius (indS S) (g e)) * (expCount G T₁ g : ℤ) -
            (∏ e, moebius (indS S) (g e)) * (expCount G T₂ g : ℤ)) := by
      rw [hs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [expCount_tensor g H₁ x, expCount_tensor g H₂ x]
      split_ifs with hL
      · simp only [d, f]
        ring
      · simp
    rw [hsplit, Finset.sum_sub_distrib, hS, sub_self]
  -- Dedekind's lemma
  have hmul : ∀ g ∈ s, ∀ x y, f g (FinGraph.mul x y) = f g x * f g y := by
    intro g _ x y
    simp only [f]
    rw [homCount_finGraph_mul]
    push_cast
    rfl
  have hnz : ∀ g ∈ s, ∃ x, f g x ≠ 0 := by
    intro g _
    have := Fintype.ofFinite (GexV G g)
    refine ⟨toFinGraph (gexGraph G g), ?_⟩
    have hpos : 0 < homCount (gexGraph G g) (toFinGraph (gexGraph G g)).2 :=
      Nat.card_pos_iff.2 ⟨⟨(Iso.map _ _).toHom⟩, inferInstance⟩
    simp only [f]
    exact_mod_cast hpos.ne'
  let φ : FinGraph → ℤ := fun x => (homCount (⊤ : SimpleGraph (Fin N)) x.2 : ℤ)
  have hD := sum_filter_eq_zero_of_dedekind FinGraph.mul f s hmul hnz d hsum φ
  -- the functions equal to `hom(K_N, ·)` are those of expansions isomorphic to `K_N`
  have hfilter : s.filter (fun g => f g = φ) =
      (Finset.univ : Finset (OEdge G → Finset (Fin r × Fin r))).filter
        (fun g => GexLoopless G g ∧ Nonempty (gexGraph G g ≃g (⊤ : SimpleGraph (Fin N)))) := by
    ext g
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
    intro _
    constructor
    · intro hfg
      have := Fintype.ofFinite (GexV G g)
      exact nonempty_iso_top_of_homCount_eq _ _ fun N X => by
        have := congrFun hfg ⟨N, X⟩
        simp only [f, φ] at this
        exact_mod_cast this
    · rintro ⟨φg⟩
      funext x
      simp only [f, φ]
      rw [homCount_congr_left φg]
  have hd : ∀ g ∈ s.filter (fun g => f g = φ), d g =
      (∏ e, moebius (indS S) (g e)) * ((homCount (⊤ : SimpleGraph (Fin N)) H₁ : ℤ) -
        homCount (⊤ : SimpleGraph (Fin N)) H₂) := by
    intro g hg
    rw [hfilter, Finset.mem_filter] at hg
    obtain ⟨φg⟩ := hg.2.2
    simp only [d]
    rw [homCount_congr_left φg, homCount_congr_left φg]
  rw [Finset.sum_congr rfl hd, ← Finset.sum_mul, hfilter] at hD
  have hΔ : ((homCount (⊤ : SimpleGraph (Fin N)) H₁ : ℤ) -
      homCount (⊤ : SimpleGraph (Fin N)) H₂) ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast hne)
  exact hc ((mul_eq_zero.1 hD).resolve_right hΔ)

end WLTransfer
