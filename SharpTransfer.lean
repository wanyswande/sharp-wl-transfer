import AssignmentTransport
import WidthTransport

/-! Sharp transfer bounds, stated using the original HomIndist and WLTransfer definitions. -/
namespace WLCert
open SimpleGraph HomIndist WLTransfer Finset

/-- Transfer dimensions of the (r,S)-line graph operation, as in Theorem 1.5. -/
def dimensions (r : ℕ) (S : Finset ℕ) (k : ℕ) : Set ℕ :=
  {t : ℕ | 1 ≤ t ∧
    ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)}

section Orientation
variable {V : Type} [Fintype V]

/-- Break ties arbitrarily, using the ranks to enforce our orientation. -/
@[instance_reducible] noncomputable def rankOrder (ρ : V → ℕ) : LinearOrder V :=
  LinearOrder.lift' (fun x => toLex (ρ x, Fintype.equivFin V x))
    (fun _ _ h => (Fintype.equivFin V).injective (Prod.mk.inj (toLex.injective h)).2)

def source (E : Finset (V × V)) (ρ : V → ℕ)
    (h : ∀ x y, (x,y) ∈ E → ρ x < ρ y) : SimpleGraph V where
  Adj x y := (x,y) ∈ E ∨ (y,x) ∈ E
  symm.symm _ _ := Or.symm
  loopless.irrefl x hxx := lt_irrefl _ (h x x (hxx.elim id id))

theorem rank_align (E : Finset (V × V)) (ρ : V → ℕ)
    (h : ∀ x y, (x,y) ∈ E → ρ x < ρ y) :
    let _ := rankOrder ρ
    Align (source E ρ h) E := by
  let _ := rankOrder ρ
  have lt (x y : V) (he : (x,y) ∈ E) : x < y :=
    Prod.Lex.left (Fintype.equivFin V x) (Fintype.equivFin V y) (h x y he)
  refine ⟨fun x y => ⟨?_, fun he => ⟨lt x y he, Or.inl he⟩⟩⟩
  rintro ⟨hxy, h₁ | h₂⟩
  · exact h₁
  · exact False.elim (not_lt_of_ge hxy.le (lt y x h₂))

/-- Lift a noncancellation certificate directly to an exact least dimension. -/
theorem exact_of_certificate [DecidableEq V] {r k : ℕ} {S : Finset ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hS : S ⊆ range r)
    (E : Finset (V × V)) (ρ : V → ℕ) (ho : ∀ x y, (x,y) ∈ E → ρ x < ρ y)
    (hw : TreewidthLE (source E ρ ho) k)
    (m₀ : E → Matching r) (hv : ValidAssignment S E m₀)
    (hc : RealizesKn E m₀ (r * (k + 1)))
    (hcert : ∀ F : Finset (E → Matching r), m₀ ∈ F →
      (∀ m ∈ F, ValidAssignment S E m ∧ RealizesKn E m (r * (k + 1))) →
      (∑ m ∈ F, AssignWeight S E m) ≠ 0) :
    IsLeast (dimensions r S k) (r * k + r - 1) := by
  let _ := rankOrder ρ
  have a : Align (source E ρ ho) E := rank_align E ρ ho
  have hn := a.nonzero S m₀ hv hc hcert
  have hrS : r ∉ S := fun h => (lt_irrefl r) (mem_range.mp (hS h))
  refine ⟨((wlTransfer_rsLineGraph_bounds' r hr S hS).2 k (by omega)).1, ?_⟩
  rintro t ⟨_, ht⟩
  by_contra hlt
  obtain ⟨n₁,n₂,H₁,H₂,hH,hd⟩ :=
    exists_not_wlEquiv_rsLineGraph_of_coeffTop_ne_zero (t := t) hrS _ hw
      (by rw [Nat.mul_succ]; omega) hn
  exact hd (ht n₁ n₂ H₁ H₂ hH)

end Orientation

def bipRank {r k : ℕ} : BipV r k → ℕ
  | .inl _ => 1
  | .inr _ => 0

theorem bip_increases {r k : ℕ} (x y : BipV r k) (h : (x,y) ∈ bipEdges r k) :
    bipRank x < bipRank y := by
  rcases mem_union.mp h with h' | h'
  · obtain ⟨q,_,he⟩ := mem_image.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Nat.zero_lt_one
  · obtain ⟨q,_,he⟩ := mem_image.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Nat.zero_lt_one

/-- The example in the paragraph after Theorem 1.5 of arXiv:2611.05366v1. -/
theorem tau_3_1_2 :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv 2 (rsLineGraph 3 {1} H₁) (rsLineGraph 3 {1} H₂)} 8 := by
  obtain ⟨_, _, m, hv, hc, hall⟩ := tau_3_1_2_witness
  exact exact_of_certificate (r := 3) (k := 2) (S := {1}) (by decide) (by decide)
    (by decide) (bipEdges 3 2) bipRank bip_increases
    (bip_width (by decide) (fun _ _ h => h)) m hv hc hall

/-- The same construction works for all the complementary sizes satisfying the sign criterion. -/
theorem exact_bip {r k t₁ t₂ : ℕ} {S : Finset ℕ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hS : S ⊆ range r) (h0 : 0 ∉ S)
    (hsign : ∀ t, 1 ≤ t → t ≤ r - 1 → 0 ≤ (-1 : ℤ) ^ (t - 1) * alpha S t)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ = r)
    (ha₁ : alpha S t₁ ≠ 0) (ha₂ : alpha S t₂ ≠ 0) :
    IsLeast (dimensions r S k) (r * k + r - 1) := by
  obtain ⟨_,_,m,hv,hc,hall⟩ := bipartite_beta_nonzero hr hk h0 hsign ht₁ ht₂ hsum ha₁ ha₂
  exact exact_of_certificate (by omega) hk hS (bipEdges r k) bipRank bip_increases
    (bip_width hk (fun _ _ h => h)) m hv hc hall

theorem exact_singleton_one {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    IsLeast (dimensions r {1} k) (r * k + r - 1) := by
  refine exact_bip (t₁ := 1) (t₂ := r-1) hr hk ?_ (by simp)
    (fun t ht _ => alpha_singleton_one_sign t ht) (by omega) (by omega) (by omega)
    (alpha_singleton_one_ne_zero _ (by omega)) (alpha_singleton_one_ne_zero _ (by omega))
  simp
  omega

def pathRank {r k L : ℕ} : PathV r k L → ℕ
  | .inl a => a.val * L
  | .inr (q, i) => q.1.1.1.val * L + (i.val + 1)

private theorem rank_mid {r k L : ℕ} (q : BipQ r k) (t : Fin (L + 1)) (ht : t.val < L) :
    pathRank (pathNode q t) = q.1.1.1.val * L + t.val := by
  by_cases h : t.val = 0
  · rw [pathNode_zero q t h]
    simp [pathRank, h]
  rw [pathNode_mid q t h (by omega)]
  dsimp [pathRank]
  omega

theorem path_increases {r k L : ℕ} (x y : PathV r k L)
    (h : (x, y) ∈ pathEdges r k L) : pathRank x < pathRank y := by
  obtain ⟨⟨q, i⟩, _, hp⟩ := mem_image.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  change pathRank (pathNode q i.castSucc) < pathRank (pathNode q i.succ)
  rw [rank_mid q i.castSucc i.isLt]
  by_cases he : i.succ.val = L
  · have hpos : 1 ≤ L := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    rw [pathNode_last hpos q _ he]
    have hle : q.1.1.1.val + 1 ≤ q.1.1.2.val := q.1.2
    have hmul := Nat.mul_le_mul_right L hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp [pathRank]
    omega
  · have ht : i.succ.val < L := by omega
    rw [rank_mid q i.succ ht]
    simp

/-- No sign assumption, provided the step size divides r. -/
theorem exact_path {r k L d : ℕ} {S : Finset ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hS : S ⊆ range r)
    (hL : 2 ≤ L) (hd : 1 ≤ d) (hLd : L * d = r)
    (hm : r - d ∈ S) (hmin : ∀ x ∈ S, r - d ≤ x) :
    IsLeast (dimensions r S k) (r * k + r - 1) := by
  obtain ⟨D, hw, m, hv, hc, _, hall⟩ := path_beta_nonzero hk hL hd hLd hm hmin
  refine exact_of_certificate hr hk hS (pathEdges r k L) pathRank path_increases
    (rooted_width D (fun _ _ h => h) hw) m hv hc ?_
  intro F hF h
  exact ne_of_gt (lt_of_lt_of_le Int.zero_lt_one (hall F hF h))

/-- For all r ≥ 2 and k ≥ 2, including k < r. -/
theorem exact_r_line {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ →
          WLEquiv k (rsLineGraph r {r-1} H₁) (rsLineGraph r {r-1} H₂)} (r * k + r - 1) := by
  refine exact_path (r := r) (k := k) (S := {r - 1}) (L := r) (d := 1) hr hk ?_
    hr le_rfl (mul_one r) (by simp) ?_
  · simp
    omega
  · intro x hx
    simp at hx
    omega

theorem exact_triangle_graph {k : ℕ} (hk : 2 ≤ k) :
    IsLeast (dimensions 3 {2} k) (3 * k + 2) := by
  have h := exact_r_line (r := 3) (by decide) hk
  rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega] at h
  exact h

end WLCert
