/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.Expansion.Quotient
public import WLTransfer.Expansion.Forest
public import HomIndist.Basic.WLEquiv

/-!
# Upper bound for the transfer through the `(r,S)`-line graph

If `r ∉ S`, `tw(G) ≤ k` and `H₁ ≡_{WL(r(k+1)-1)} H₂`, then
`hom(G, Λ_{r,S}(H₁)) = hom(G, Λ_{r,S}(H₂))`. Hence `H₁ ≡_{WL(rk+r-1)} H₂` implies
`Λ_{r,S}(H₁) ≡_{WL(k)} Λ_{r,S}(H₂)`, which is the upper bound `τ_{r,S}(k) ≤ rk + r - 1` of
Theorem 1.5 of arXiv:2611.05366v1 (and Lemma 4.7 for `r = 2`, `S = {1}`).

Proof: in the gadget expansion every term is either `0` (an expansion with a loop) or a
homomorphism count from a gadget expansion of treewidth at most `r(k+1) - 1`, which `WL(r(k+1)-1)`
equivalence preserves.
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist

variable {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]

/-- If every gadget expansion of `G` has treewidth at most `t`, then `WL(t)` equivalence preserves
every count `N_g`. -/
theorem expCount_eq_of_forall_treewidthLE {V : Type} [Fintype V] [LinearOrder V] {r t : ℕ} {G : SimpleGraph V}
    {g : OEdge G → Finset (Fin r × Fin r)} (htw : TreewidthLE (gexGraph G g) t)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hH : WLEquiv t H₁ H₂) :
    expCount G H₁ g = expCount G H₂ g := by
  by_cases hL : GexLoopless G g
  · rw [expCount_eq_homCount hL, expCount_eq_homCount hL]
    -- relabel the expansion by `Fin n`
    let e := Finite.equivFin (GexV G g)
    let φ := Iso.map e (gexGraph G g)
    rw [homCount_congr_left φ, homCount_congr_left φ]
    exact hH _ _ ((treewidthLE_congr φ _).1 htw)
  · rw [expCount_eq_zero hL, expCount_eq_zero hL]

/-- If every gadget expansion of `G` has treewidth at most `t`, then `WL(t)` equivalence preserves
`hom(G, Λ_{r,S}(·))`. -/
theorem homCount_rsLineGraph_eq_of_forall_treewidthLE {V : Type} [Fintype V] [LinearOrder V] {r t : ℕ}
    {S : Finset ℕ} (hrS : r ∉ S) {G : SimpleGraph V} (htw : ∀ g : OEdge G → Finset (Fin r × Fin r),
      TreewidthLE (gexGraph G g) t)
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hH : WLEquiv t H₁ H₂) :
    homCount G (rsLineGraph r S H₁) = homCount G (rsLineGraph r S H₂) := by
  classical
  have e₁ := expansion (H := H₁) hrS G
  have e₂ := expansion (H := H₂) hrS G
  have hsum : ((r.factorial ^ Fintype.card V * homCount G (rsLineGraph r S H₁) : ℕ) : ℤ) =
      ((r.factorial ^ Fintype.card V * homCount G (rsLineGraph r S H₂) : ℕ) : ℤ) := by
    rw [e₁, e₂]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [expCount_eq_of_forall_treewidthLE (htw g) hH]
  have hpos : 0 < r.factorial ^ Fintype.card V := Nat.pow_pos (Nat.factorial_pos r)
  exact Nat.eq_of_mul_eq_mul_left hpos (by exact_mod_cast hsum)

/-- The upper-bound transfer for homomorphism counts into `(r,S)`-line graphs. -/
theorem homCount_rsLineGraph_eq_of_wlEquiv {V : Type} [Fintype V] [LinearOrder V] {r k : ℕ} {S : Finset ℕ}
    (hrS : r ∉ S) {G : SimpleGraph V} (hG : TreewidthLE G k) {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (hH : WLEquiv (r * (k + 1) - 1) H₁ H₂) :
    homCount G (rsLineGraph r S H₁) = homCount G (rsLineGraph r S H₂) :=
  homCount_rsLineGraph_eq_of_forall_treewidthLE hrS (fun _ => treewidthLE_gexGraph hG) hH

/-- `H₁ ≡_{WL(r(k+1)-1)} H₂` implies `Λ_{r,S}(H₁) ≡_{WL(k)} Λ_{r,S}(H₂)` when `r ∉ S`. -/
theorem wlEquiv_rsLineGraph {r k : ℕ} {S : Finset ℕ} (hrS : r ∉ S) {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (hH : WLEquiv (r * (k + 1) - 1) H₁ H₂) :
    WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂) :=
  fun _ _ hG => homCount_rsLineGraph_eq_of_wlEquiv hrS hG hH

/-- The case `k = 1`: `H₁ ≡_{WL(r-1)} H₂` implies `Λ_{r,S}(H₁) ≡_{WL(1)} Λ_{r,S}(H₂)` when `r ∉ S`
(the upper bound `τ_{r,S}(1) ≤ r - 1` of Corollary 5.18). -/
theorem wlEquiv_rsLineGraph_one {r : ℕ} {S : Finset ℕ} (hrS : r ∉ S) {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (hH : WLEquiv (r - 1) H₁ H₂) :
    WLEquiv 1 (rsLineGraph r S H₁) (rsLineGraph r S H₂) :=
  fun _ _ hG => homCount_rsLineGraph_eq_of_forall_treewidthLE hrS
    (fun g => treewidthLE_gexGraph_of_isAcyclic (isAcyclic_of_treewidthLE_one hG) g) hH

end WLTransfer
