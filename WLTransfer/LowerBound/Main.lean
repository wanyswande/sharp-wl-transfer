/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.LowerBound.Positivity
public import WLTransfer.LineGraph.Iso
public import HomIndist.Basic.TensorProd
public import HomIndist.Basic.CompleteGraph
public import HomIndist.Combinatorics.Dedekind
public import HomIndist.Treewidth.Degeneracy
import Mathlib.Tactic.Ring

/-!
# The lower bound of Theorem 1.3, assuming Neuen's theorem

For `k ≥ 2`, if `WL(2k)` equivalence transferred to `WL(k)` equivalence of line graphs, then
`hom(G*, L(·))` would be `WL(2k)`-invariant. Expanding it, every pair `H₁ ≡_{WL(2k)} H₂` and every
finite graph `X` (via `H_i ⊗ X`) would give
`∑_g c_g (hom(Q_g, H₁) - hom(Q_g, H₂)) hom(Q_g, X) = 0`. The functions `hom(Q_g, ·)` are
multiplicative for `⊗`, so Dedekind's lemma kills the total coefficient of those equal to
`hom(K_n, ·)`. By the special case of Lovász's theorem these are exactly the `g` with `Q_g ≅ K_n`,
whose coefficients sum to at least `1`. So `hom(K_n, ·)` itself would be `WL(2k)`-invariant,
contradicting Neuen's theorem applied to `K_n ∉ T_{2k}`.

This uses Neuen's theorem only for `K_n`, and needs neither Seppelt's lemma in general nor
Lovász's theorem beyond the case of complete graphs (compare Lemma 4.15 and Theorem 2.7 of
arXiv:2611.05366v1).
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist

/-- Neuen's theorem, with exactly the type of
`HomIndist.exists_wlEquiv_homCount_ne_of_not_treewidthLE`, as a hypothesis. -/
@[expose] def NeuenStatement : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (m : ℕ) (F : SimpleGraph (Fin m)), ¬ TreewidthLE F k →
    ∃ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv k H₁ H₂ ∧ homCount F H₁ ≠ homCount F H₂

/-- Finite graphs on `Fin N`, multiplied by the tensor product. -/
abbrev FinGraph := Σ N : ℕ, SimpleGraph (Fin N)

/-- The tensor product, relabelled by `Fin`. -/
@[expose] noncomputable def FinGraph.mul (x y : FinGraph) : FinGraph :=
  ⟨x.1 * y.1, (tensorProd x.2 y.2).map finProdFinEquiv.toEmbedding⟩

/-- A graph on a finite type, relabelled by `Fin`. -/
@[expose] noncomputable def toFinGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : FinGraph :=
  ⟨Fintype.card V, G.map (Fintype.equivFin V).toEmbedding⟩

theorem homCount_finGraph_mul {V : Type*} [Finite V] (F : SimpleGraph V) (x y : FinGraph) :
    homCount F (FinGraph.mul x y).2 = homCount F x.2 * homCount F y.2 :=
  (homCount_congr_right F (Iso.map finProdFinEquiv (tensorProd x.2 y.2))).symm.trans
    (homCount_tensorProd F x.2 y.2)

open scoped Classical in
/-- `N_g(H ⊗ X) = hom(Q_g, H) * hom(Q_g, X)` for a loopless expansion, and `0` otherwise. -/
theorem expCount_tensor {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {r : ℕ}
    (g : OEdge G → Finset (Fin r × Fin r)) {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (X : FinGraph) :
    (expCount G (toFinGraph (tensorProd H X.2)).2 g : ℤ) =
      if GexLoopless G g then
        (homCount (gexGraph G g) H : ℤ) * homCount (gexGraph G g) X.2 else 0 := by
  split_ifs with hL
  · rw [expCount_eq_homCount hL]
    have h := (homCount_congr_right (gexGraph G g)
      (Iso.map (Fintype.equivFin _) (tensorProd H X.2))).symm.trans
      (homCount_tensorProd (gexGraph G g) H X.2)
    exact_mod_cast h
  · rw [expCount_eq_zero hL]
    rfl

/-- Under Neuen's theorem, for `k ≥ 2`, `WL(2k)` equivalence does not transfer to `WL(k)`
equivalence of line graphs (Lemma 4.15). -/
theorem not_wlTransfer_two_mul (hN : NeuenStatement) {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv (2 * k) H₁ H₂ → WLEquiv k H₁.lineGraph H₂.lineGraph := by
  intro htr
  classical
  set p := k + 1 with hpdef
  have hp : 3 ≤ p := by omega
  -- Neuen's pair for `K_n`, `n = 2p = 2k + 2`, at level `2k`
  obtain ⟨n₁, n₂, H₁, H₂, hH, hne⟩ :=
    hN (2 * k) (by omega) (2 * p) ⊤ (not_treewidthLE_top (by omega))
  -- the witness graph has treewidth at most `k`
  have htwG : TreewidthLE (witness p) k := by
    have := treewidthLE_witness hp
    rwa [show p - 1 = k by omega] at this
  have htwG' : TreewidthLE (toFinGraph (witness p)).2 k :=
    (treewidthLE_congr (Iso.map _ _) k).1 htwG
  -- the relation among the expansion counts, for every finite graph `X`
  let G := witness p
  obtain ⟨s, hs⟩ : ∃ s : Finset (OEdge G → Finset (Fin 2 × Fin 2)),
      s = (Finset.univ : Finset (OEdge G → Finset (Fin 2 × Fin 2))).filter (GexLoopless G ·) :=
    ⟨_, rfl⟩
  let f : (OEdge G → Finset (Fin 2 × Fin 2)) → FinGraph → ℤ :=
    fun g x => (homCount (gexGraph G g) x.2 : ℤ)
  let d : (OEdge G → Finset (Fin 2 × Fin 2)) → ℤ := fun g =>
    (∏ e, moebius (indS {1}) (g e)) *
      ((homCount (gexGraph G g) H₁ : ℤ) - homCount (gexGraph G g) H₂)
  have hsum : ∀ x, ∑ g ∈ s, d g * f g x = 0 := by
    intro x
    let T₁ := (toFinGraph (tensorProd H₁ x.2)).2
    let T₂ := (toFinGraph (tensorProd H₂ x.2)).2
    have hT : WLEquiv (2 * k) T₁ T₂ :=
      (wlEquiv_congr_left (Iso.map _ _)).1 ((wlEquiv_congr_right (Iso.map _ _)).1
        (hH.tensorProd x.2))
    have hG := htr _ _ T₁ T₂ hT _ _ htwG'
    have hG₁ : homCount G T₁.lineGraph = homCount G T₂.lineGraph := by
      have e : ∀ {W : Type} [Finite W] (X : SimpleGraph W),
          homCount G X = homCount (toFinGraph (witness p)).2 X :=
        fun X => homCount_congr_left (Iso.map (Fintype.equivFin (WV p)) G) X
      exact (e _).trans (hG.trans (e _).symm)
    have hG₂ : homCount G (rsLineGraph 2 {1} T₁) = homCount G (rsLineGraph 2 {1} T₂) :=
      (homCount_congr_right G lineGraphIso).symm.trans
        (hG₁.trans (homCount_congr_right G lineGraphIso))
    have e₁ := expansion (H := T₁) (S := {1}) (r := 2) (by simp) G
    have e₂ := expansion (H := T₂) (S := {1}) (r := 2) (by simp) G
    rw [hG₂] at e₁
    have hS := e₁.symm.trans e₂
    have hsplit : ∑ g ∈ s, d g * f g x =
        ∑ g : OEdge G → Finset (Fin 2 × Fin 2),
          ((∏ e, moebius (indS {1}) (g e)) * (expCount G T₁ g : ℤ) -
            (∏ e, moebius (indS {1}) (g e)) * (expCount G T₂ g : ℤ)) := by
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
  let φ : FinGraph → ℤ := fun x => (homCount (⊤ : SimpleGraph (Fin (2 * p))) x.2 : ℤ)
  have hD := sum_filter_eq_zero_of_dedekind FinGraph.mul f s hmul hnz d hsum φ
  -- the functions equal to `hom(K_n, ·)` come from expansions isomorphic to `K_n`
  have hiso : ∀ g ∈ s.filter (fun g => f g = φ),
      Nonempty (gexGraph G g ≃g (⊤ : SimpleGraph (Fin (2 * p)))) := by
    intro g hg
    have hfg := (Finset.mem_filter.1 hg).2
    have := Fintype.ofFinite (GexV G g)
    exact nonempty_iso_top_of_homCount_eq _ _ fun N X => by
      have := congrFun hfg ⟨N, X⟩
      simp only [f, φ] at this
      exact_mod_cast this
  have hd : ∀ g ∈ s.filter (fun g => f g = φ), d g =
      (∏ e, moebius (indS {1}) (g e)) * ((homCount (⊤ : SimpleGraph (Fin (2 * p))) H₁ : ℤ) -
        homCount (⊤ : SimpleGraph (Fin (2 * p))) H₂) := by
    intro g hg
    obtain ⟨φg⟩ := hiso g hg
    simp only [d]
    rw [homCount_congr_left φg, homCount_congr_left φg]
  rw [Finset.sum_congr rfl hd, ← Finset.sum_mul] at hD
  have hΔ : ((homCount (⊤ : SimpleGraph (Fin (2 * p))) H₁ : ℤ) -
      homCount (⊤ : SimpleGraph (Fin (2 * p))) H₂) ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast hne)
  have hzero := (mul_eq_zero.1 hD).resolve_right hΔ
  -- positivity: the class of `K_n` has total coefficient at least `1`
  have hgs : gstar p ∈ s.filter (fun g => f g = φ) := by
    refine Finset.mem_filter.2 ⟨by rw [hs]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      gexLoopless_gstar⟩, ?_⟩
    funext x
    simp only [f, φ]
    rw [homCount_congr_left gexIsoTop]
  have hnn : ∀ g ∈ s.filter (fun g => f g = φ), 0 ≤ ∏ e, moebius (indS {1}) (g e) := by
    intro g hg
    obtain ⟨φg⟩ := hiso g hg
    have hgs' : g ∈ s := Finset.filter_subset _ s hg
    have hL : GexLoopless G g := by
      rw [hs, Finset.mem_filter] at hgs'
      exact hgs'.2
    have hcard := card_le_one_of_card_edgeSet hL (natCard_edgeSet_of_iso φg)
    exact Finset.prod_nonneg fun e _ => by
      rcases moebius_indS_one_of_card_le_one (hcard e) with h | h <;> simp [h]
  have h₁ := Finset.single_le_sum hnn hgs
  have hone : ∏ e, moebius (indS {1}) (gstar p e) = 1 :=
    Finset.prod_eq_one fun e _ => by
      obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (card_gstar e)
      rw [hq, moebius_indS_one_singleton]
  rw [hone, hzero] at h₁
  omega

/-- Theorem 1.3, case `k ≥ 2`, assuming Neuen's theorem: `τ_L(k) = 2k + 1`. -/
theorem isLeast_wlTransfer_lineGraph_of_two_le_of_neuen (hN : NeuenStatement) (k : ℕ)
    (hk : 2 ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k H₁.lineGraph H₂.lineGraph} (2 * k + 1) := by
  refine ⟨mem_lineGraph_transfer_two_mul_add_one k, fun t ⟨_, htr⟩ => ?_⟩
  by_contra hlt
  push Not at hlt
  exact not_wlTransfer_two_mul hN hk fun n₁ n₂ H₁ H₂ h =>
    htr n₁ n₂ H₁ H₂ (h.mono (by omega))

end WLTransfer
