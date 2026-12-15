import Dichotomy

open HomIndist WLTransfer

/-! External statement checks, independent of the local dimensions abbreviation. -/
example : IsLeast {t : ℕ | 1 ≤ t ∧
    ∀ (n₁ n₂ : ℕ) (X : SimpleGraph (Fin n₁)) (Y : SimpleGraph (Fin n₂)),
      WLEquiv t X Y → WLEquiv 2 (rsLineGraph 3 {1} X) (rsLineGraph 3 {1} Y)} 8 :=
  WLCert.tau_3_1_2

example (r k : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (X : SimpleGraph (Fin n₁)) (Y : SimpleGraph (Fin n₂)),
        WLEquiv t X Y → WLEquiv k (rsLineGraph r {r-1} X) (rsLineGraph r {r-1} Y)}
      (r * (k + 1) - 1) := by
  rw [Nat.mul_succ]
  exact WLCert.exact_r_line hr hk

#check WLCert.tau_3_1_2
#check WLCert.exact_r_line
#check WLCert.exact_singleton_one
#check WLCert.exact_triangle_graph
#print WLCert.dimensions
#print HomIndist.WLEquiv
#print WLTransfer.rsLineGraph
#print axioms WLCert.Align.top_iff
#print axioms WLCert.Align.of_loopless
#print axioms WLCert.Align.nonzero
#print axioms WLCert.rooted_width
#print axioms WLCert.bip_width
#print axioms WLCert.exact_of_certificate
#print axioms WLCert.tau_3_1_2
#print axioms WLCert.exact_singleton_one
#print axioms WLCert.exact_bip
#print axioms WLCert.exact_path
#print axioms WLCert.exact_r_line
#print axioms WLCert.exact_triangle_graph

/-- Restate the final result independently, with the unsimplified r(k+1) form. -/
example (r k : ℕ) (S : Finset ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hs : S ⊆ Finset.range r) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (X : SimpleGraph (Fin n₁)) (Y : SimpleGraph (Fin n₂)),
        WLEquiv t X Y → WLEquiv k (rsLineGraph r S X) (rsLineGraph r S Y)}
      (if k = 1 ∨ S = ∅ ∨ S = Finset.range r then r - 1 else r * (k+1) - 1) := by
  rw [Nat.mul_succ]
  exact WLCert.sharp_rs_transfer r hr S hs k hk

example : IsLeast (WLCert.dimensions 5 {2,4} 2) 14 :=
  WLCert.exact_nontrivial (by decide) (by decide) (by decide) (by decide) (by decide)
example : IsLeast (WLCert.dimensions 4 {0} 2) 11 :=
  WLCert.exact_nontrivial (by decide) (by decide) (by decide) (by decide) (by decide)
example : IsLeast (WLCert.dimensions 4 (Finset.range 4) 2) 3 := by
  simpa only [WLCert.dimensions, or_true, if_true] using
    WLCert.sharp_rs_transfer 4 (by decide) (Finset.range 4) (by decide) 2 (by decide)

#check WLCert.sharp_rs_transfer
#print HomIndist.TreewidthLE
#print HomIndist.homCount
#print axioms WLCert.right_profile_iso
#print axioms WLCert.separate_of_target
#print axioms WLCert.Align.target_iff
#print axioms WLCert.Align.nonzero_target
#print axioms WLCert.wide_of_clique
#print axioms WLCert.universal_beta_nonzero
#print axioms WLCert.exact_positive
#print axioms WLCert.contract_width
#print axioms WLCert.Mixed.invariant
#print axioms WLCert.wl_complement
#print axioms WLCert.rs_compl
#print axioms WLCert.exact_nontrivial
#print axioms WLCert.exact_empty
#print axioms WLCert.sharp_rs_transfer
