import ContractWidth
import HomIndist.Basic.WLEquiv

/-!
For a test graph of bounded treewidth, resolve each complement constraint into
three cases: unrestricted, identified, or adjacent. At the leaves, the tests are
homomorphism counts on minors of the original graph.
-/

namespace WLCert
open SimpleGraph HomIndist Finset
open scoped Classical
namespace Mixed
variable {V W : Type} [Fintype V] [Fintype W]

def Good (A C : V → V → Prop) (B : Finset (V × V)) (H : SimpleGraph W)
    (f : V → W) : Prop :=
  (∀ x y, A x y → H.Adj (f x) (f y)) ∧
  (∀ x y, C x y → f x = f y) ∧
  (∀ e ∈ B, Hᶜ.Adj (f e.1) (f e.2))

noncomputable def count (A C : V → V → Prop) (B : Finset (V × V)) (H : SimpleGraph W) : ℕ :=
  (univ.filter (Good A C B H)).card

def plus (R : V → V → Prop) (e : V × V) (x y : V) : Prop :=
  R x y ∨ (x,y) = e

omit [Fintype V] in
private theorem plus_iff (R P : V → V → Prop) (e : V × V) :
    (∀ x y, plus R e x y → P x y) ↔
      (∀ x y, R x y → P x y) ∧ P e.1 e.2 := by
  refine ⟨fun h => ⟨fun x y hr => h x y (.inl hr),h _ _ (.inr rfl)⟩, ?_⟩
  rintro ⟨h,h'⟩ x y (hxy | he)
  · exact h x y hxy
  · subst e
    exact h'

theorem split (A C : V → V → Prop) (B : Finset (V × V)) (e : V × V) (H : SimpleGraph W) :
    count A C (insert e B) H + count (plus A e) C B H + count A (plus C e) B H =
      count A C B H := by
  simp only [count,card_filter,← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  have he : Good A C (insert e B) H f ↔ Good A C B H f ∧ Hᶜ.Adj (f e.1) (f e.2) := by
    simp only [Good,forall_mem_insert]
    tauto
  have ha : Good (plus A e) C B H f ↔ Good A C B H f ∧ H.Adj (f e.1) (f e.2) := by
    unfold Good
    rw [plus_iff A (fun x y => H.Adj (f x) (f y)) e]
    tauto
  have hc : Good A (plus C e) B H f ↔ Good A C B H f ∧ f e.1 = f e.2 := by
    unfold Good
    rw [plus_iff C (fun x y => f x = f y) e]
    tauto
  simp only [he,ha,hc,compl_adj]
  by_cases hg : Good A C B H f
  · by_cases heq : f e.1 = f e.2
    · simp [hg,heq]
    · by_cases hadj : H.Adj (f e.1) (f e.2) <;> simp [hg,heq,hadj]
  · simp [hg]

theorem count_subtype (A C : V → V → Prop) (B : Finset (V × V)) (H : SimpleGraph W) :
    count A C B H = Nat.card {f : V → W // Good A C B H f} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem base (A C : V → V → Prop) (H : SimpleGraph W)
    (hn : ∀ x y, A x y → Quot.mk C x ≠ Quot.mk C y) :
    count A C ∅ H = homCount (contracted A C) H := by
  let U := {f : V → W // Good A C ∅ H f}
  let q := Quot.mk C
  let lift (f : U) : Quot C → W := Quot.lift f.val f.property.2.1
  let e : U ≃ (contracted A C →g H) := {
    toFun := fun f => ⟨lift f, by
      rintro x y ⟨_, ⟨a,b,hab,rfl,rfl⟩ | ⟨a,b,hab,rfl,rfl⟩⟩
      · exact f.property.1 a b hab
      · exact (f.property.1 a b hab).symm⟩
    invFun := fun g => ⟨fun x => g (q x),
      fun x y h => g.map_rel ⟨hn x y h, Or.inl ⟨x,y,h,rfl,rfl⟩⟩,
      fun _ _ h => congrArg g (Quot.sound h), by simp⟩
    left_inv := fun _ => rfl
    right_inv := fun g => by
      ext a
      induction a using Quot.ind
      rfl }
  rw [count_subtype,homCount]
  exact Nat.card_congr e

theorem impossible (A C : V → V → Prop) (H : SimpleGraph W) {x y : V}
    (ha : A x y) (he : Quot.mk C x = Quot.mk C y) : count A C ∅ H = 0 := by
  rw [count_subtype]
  have : IsEmpty {f : V → W // Good A C ∅ H f} :=
    ⟨fun f => (f.property.1 x y ha).ne
      (congrArg (Quot.lift f.val f.property.2.1) he)⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

variable {W' : Type} [Fintype W'] {k : ℕ}

theorem invariant {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph W'}
    (hw : TreewidthLE G k) (h : WLEquiv k H K) (B : Finset (V × V))
    (hb : ∀ e ∈ B, G.Adj e.1 e.2) (A C : V → V → Prop)
    (ha : ∀ x y, A x y → G.Adj x y) (hc : ∀ x y, C x y → G.Adj x y) :
    count A C B H = count A C B K := by
  induction B using Finset.induction_on generalizing A C with
  | empty =>
    by_cases hn : ∀ x y, A x y → Quot.mk C x ≠ Quot.mk C y
    · rw [base A C H hn, base A C K hn]
      let _ := Fintype.ofFinite (Quot C)
      let e := Iso.map (Fintype.equivFin (Quot C)) (contracted A C)
      rw [homCount_congr_left e H, homCount_congr_left e K]
      exact h _ _ ((treewidthLE_congr e k).mp (contract_width hw ha hc))
    · push Not at hn
      obtain ⟨x,y,he,heq⟩ := hn
      rw [impossible A C H he heq,impossible A C K he heq]
  | @insert e B _ ih =>
    have hb' : G.Adj e.1 e.2 ∧ ∀ p ∈ B, G.Adj p.1 p.2 :=
      ⟨hb e (mem_insert_self _ _), fun p hp => hb p (mem_insert_of_mem hp)⟩
    have mono (R : V → V → Prop) (hr : ∀ x y, R x y → G.Adj x y) :
        ∀ x y, plus R e x y → G.Adj x y := (plus_iff _ _ _).mpr ⟨hr,hb'.1⟩
    have h₁ := ih hb'.2 A C ha hc
    have h₂ := ih hb'.2 (plus A e) C (mono A ha) hc
    have h₃ := ih hb'.2 A (plus C e) ha (mono C hc)
    have hsplit := split A C B e H
    have := split A C B e K
    omega

def noneRel (V : Type) : V → V → Prop := fun _ _ => False

noncomputable def allEdges (G : SimpleGraph V) :=
  univ.filter fun p : V × V => G.Adj p.1 p.2

theorem allEdges_count (G : SimpleGraph V) (H : SimpleGraph W) :
    count (noneRel V) (noneRel V) (allEdges G) H = homCount G Hᶜ := by
  rw [count_subtype,homCount]
  refine Nat.card_congr ⟨fun f => ⟨f.val, fun {x y} h => f.property.2.2 (x,y)
    (mem_filter.mpr ⟨mem_univ _,h⟩)⟩, fun g => ⟨g,fun _ _ h => False.elim h,
      fun _ _ h => False.elim h,fun _ h => g.map_rel (mem_filter.mp h).2⟩,
      fun _ => rfl,fun _ => rfl⟩

end Mixed

open Mixed in
theorem wl_complement {W W' : Type} [Finite W] [Finite W'] {k : ℕ}
    {H : SimpleGraph W} {K : SimpleGraph W'} (h : WLEquiv k H K) : WLEquiv k Hᶜ Kᶜ := by
  classical
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite W'
  intro n G hw
  rw [← allEdges_count,← allEdges_count]
  exact invariant hw h (allEdges G) (fun _ he => (mem_filter.mp he).2)
    _ _ (fun _ _ he => False.elim he) (fun _ _ he => False.elim he)

end WLCert
