import IndependentSpec
import Dichotomy

namespace Review
open HomIndist WLTransfer
variable {V W : Type} [Finite V] [Finite W]

theorem maps_eq (G : SimpleGraph V) (H : SimpleGraph W) :
    MapsCount G H = homCount G H := by
  unfold MapsCount homCount
  exact Nat.card_congr {
    toFun := fun f => ⟨f.val, fun {x y} h => f.property x y h⟩
    invFun := fun f => ⟨f, fun _ _ h => f.map_rel h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem agree_iff {k : ℕ} {X : SimpleGraph V} {Y : SimpleGraph W} :
    Agree k X Y ↔ WLEquiv k X Y := by
  simp only [Agree, WLEquiv, Small, TreewidthLE, maps_eq]

omit [Finite V] in
def cliqueIso [DecidableEq V] (r : ℕ) (S : Finset ℕ) (H : SimpleGraph V) :
    Transform r S H ≃g rsLineGraph r S H where
  toEquiv := {
    toFun := fun p => ⟨p.val, ⟨fun {x} hx {y} hy h => p.property.2 x hx y hy h, p.property.1⟩⟩
    invFun := fun p => ⟨p.val, p.property.card_eq,
      fun _ hx _ hy h => p.property.isClique hx hy h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  map_rel_iff' := by
    intro x y
    simp only [rsLineGraph, Transform, Ne, Subtype.ext_iff, Equiv.coe_fn_mk]

theorem out_iff [DecidableEq V] [DecidableEq W] {r k : ℕ} {S : Finset ℕ}
    {X : SimpleGraph V} {Y : SimpleGraph W} :
    Agree k (Transform r S X) (Transform r S Y) ↔
      WLEquiv k (rsLineGraph r S X) (rsLineGraph r S Y) :=
  agree_iff.trans ((wlEquiv_congr_left (cliqueIso r S X)).trans
    (wlEquiv_congr_right (cliqueIso r S Y)))

theorem accurate_threshold (r : ℕ) (hr : 2 ≤ r) (S : Finset ℕ)
    (hS : S ⊆ Finset.range r) (k : ℕ) (hk : 1 ≤ k) (t : ℕ) (ht : 1 ≤ t) :
    Preserves r S k t ↔ cutoff r S k ≤ t := by
  have h := WLCert.sharp_rs_transfer r hr S hS k hk
  have hc : cutoff r S k =
      (if k = 1 ∨ S = ∅ ∨ S = Finset.range r then r - 1 else r * k + r - 1) := by
    have hh : (1 < k ∧ S.Nonempty ∧ S ≠ Finset.range r) ↔
        ¬(k = 1 ∨ S = ∅ ∨ S = Finset.range r) := by
      have hk' : 1 < k ↔ k ≠ 1 := by omega
      rw [hk', Finset.nonempty_iff_ne_empty, not_or, not_or]
    simp only [cutoff, hh, ite_not, Nat.mul_succ]
  rw [hc]
  constructor
  · intro htr
    exact h.2 ⟨ht, fun m n X Y he => out_iff.mp (htr m n X Y (agree_iff.mpr he))⟩
  · intro le m n X Y he
    exact out_iff.mpr (h.1.2 m n X Y (WLEquiv.mono le (agree_iff.mp he)))

theorem lower_witness (r : ℕ) (hr : 2 ≤ r) (S : Finset ℕ)
    (hS : S ⊆ Finset.range r) (k : ℕ) (hk : 1 ≤ k) (t : ℕ) (ht : 1 ≤ t)
    (hlt : t < cutoff r S k) :
    ∃ (m n : ℕ) (X : SimpleGraph (Fin m)) (Y : SimpleGraph (Fin n)),
      Agree t X Y ∧ ¬ Agree k (Transform r S X) (Transform r S Y) := by
  by_contra! h
  exact (not_le_of_gt hlt) ((accurate_threshold r hr S hS k hk t ht).mp h)

#print axioms accurate_threshold
#print axioms lower_witness
end Review
