import WLTransferProof
import WLTransfer.RS.Alpha
import WLTransfer.RS.LowerBound
import WLTransfer.RS.Bounds

/-!
Reindexing the author's sum over all assignments by our matching certificates.
All inputs are explicit and every raw assignment with a loopless expansion has
a unique matching preimage. We do not assume that arbitrary matchings are loopless.
-/

namespace WLCert

open SimpleGraph Finset HomIndist WLTransfer

instance finiteMatching (r : ℕ) : Finite (Matching r) :=
  Finite.of_injective Matching.pairs (by
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ h
    have : a = b := h
    subst b
    rfl)

section
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {E : Finset (V × V)} {r N : ℕ}

/-- The chosen linear order orients every edge in the prescribed direction. -/
structure Align (G : SimpleGraph V) (E : Finset (V × V)) : Prop where
  edge : ∀ x y, (x < y ∧ G.Adj x y) ↔ (x,y) ∈ E

namespace Align

def index (a : Align G E) : OEdge G ≃ ↥E where
  toFun e := ⟨e.1, (a.edge _ _).mp e.2⟩
  invFun e := ⟨e.1, (a.edge _ _).mpr e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def raw (a : Align G E) (m : E → Matching r) (e : OEdge G) :=
  (m (a.index e)).pairs

omit [Fintype V] in
theorem raw_injective (a : Align G E) : Function.Injective (a.raw (r := r)) := by
  intro m n h
  funext e
  have he : (m e).pairs = (n e).pairs := congrFun h (a.index.symm e)
  suffices Function.Injective (Matching.pairs (r := r)) from this he
  rintro ⟨p,_,_⟩ ⟨q,_,_⟩ hp
  have : p = q := hp
  subst q
  rfl

omit [Fintype V] in
/-- A collision within a single matching would identify distinct ports of one vertex. -/
theorem of_loopless (a : Align G E) (g : OEdge G → Finset (Fin r × Fin r))
    (h : GexLoopless G g) : ∃ m : E → Matching r, a.raw m = g := by
  have eq (e : OEdge G) (p : Fin r × Fin r) (hp : p ∈ g e) :
      Quot.mk (gexRel G g) (e.1.1, p.1) = Quot.mk _ (e.1.2, p.2) :=
    Quot.sound ⟨e, hp, rfl, rfl⟩
  let m : OEdge G → Matching r := fun e => {
    pairs := g e
    left_inj := by
      intro p hp q hq hh
      by_contra ne
      apply h e.1.2 p.2 q.2 ne
      rw [← eq e p hp, ← eq e q hq, hh]
    right_inj := by
      intro p hp q hq hh
      by_contra ne
      apply h e.1.1 p.1 q.1 ne
      rw [eq e p hp, eq e q hq, hh] }
  exact ⟨fun e => m (a.index.symm e), rfl⟩

omit [Fintype V] in
theorem slot_eq (a : Align G E) (m : E → Matching r) (x y : V × Fin r) :
    Quot.mk (gexRel G (a.raw m)) x = Quot.mk _ y ↔ IdentRel E m x y := by
  constructor
  · intro h
    have hh := Quot.eqvGen_exact h
    clear h
    induction hh with
    | rel x y h =>
      rcases h with ⟨e, hp, hx, hy⟩
      exact Relation.EqvGen.rel _ _ ⟨a.index e, Or.inl ⟨hx,hy,hp⟩⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel x y h =>
      rcases h with ⟨e, ⟨hx,hy,hp⟩ | ⟨hx,hy,hp⟩⟩
      · exact Quot.sound ⟨a.index.symm e,hp,hx,hy⟩
      · exact Eq.symm (Quot.sound ⟨a.index.symm e,hp,hy,hx⟩)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Fintype V] in
theorem top_iff (a : Align G E) (m : E → Matching r) (N : ℕ) :
    RealizesKn E m N ↔
    GexLoopless G (a.raw m) ∧
      Nonempty (gexGraph G (a.raw m) ≃g (⊤ : SimpleGraph (Fin N))) := by
  constructor
  · rintro ⟨π, hπ, hsur, hinj, hc⟩
    have he (x y) : π x = π y ↔ Quot.mk (gexRel G (a.raw m)) x = Quot.mk _ y :=
      (hπ x y).trans (a.slot_eq m x y).symm
    let f : GexV G (a.raw m) → Fin N := Quot.lift π (fun x y h => (he x y).mpr (Quot.sound h))
    have hf : Function.Injective f := by
      intro x y h
      obtain ⟨u,rfl⟩ := Quot.exists_rep x
      obtain ⟨v,rfl⟩ := Quot.exists_rep y
      exact (he u v).mp h
    have onto : Function.Surjective f := by
      intro z
      obtain ⟨w,hw⟩ := hsur z
      exact ⟨Quot.mk _ w,hw⟩
    refine ⟨fun w i j ne h => ne (hinj w i j ((he _ _).mpr h)),
      ⟨⟨Equiv.ofBijective f ⟨hf,onto⟩, ?_⟩⟩⟩
    intro x y
    change (⊤ : SimpleGraph (Fin N)).Adj (f x) (f y) ↔ _
    rw [top_adj]
    constructor
    · intro ne
      obtain ⟨_, w, i, j, hi, hj⟩ := hc (f x) (f y) ne
      have hij : i ≠ j := fun h => ne (by rw [← hi, ← hj,h])
      exact ⟨fun h => ne (congrArg f h), Or.inl ⟨w,i,j,hij,hf hi,hf hj⟩⟩
    · exact fun h => hf.ne h.ne
  · rintro ⟨hl, ⟨e⟩⟩
    let q := Quot.mk (gexRel G (a.raw m))
    refine ⟨fun x => e (q x), fun x y => e.injective.eq_iff.trans (a.slot_eq m x y), ?_, ?_, ?_⟩
    · intro u
      obtain ⟨z,rfl⟩ := e.surjective u
      obtain ⟨x,rfl⟩ := Quot.exists_rep z
      exact ⟨x,rfl⟩
    · intro w i j h
      exact Classical.byContradiction fun ne => hl w i j ne (e.injective h)
    · intro u v hne
      obtain ⟨x,rfl⟩ := e.surjective u
      obtain ⟨y,rfl⟩ := e.surjective v
      have h := e.map_adj_iff.mp ((top_adj _ _).mpr hne)
      refine ⟨hne, ?_⟩
      rcases h with ⟨_, ⟨w,i,j,_,hi,hj⟩ | ⟨w,i,j,_,hi,hj⟩⟩
      · exact ⟨w,i,j,congrArg e hi,congrArg e hj⟩
      · exact ⟨w,j,i,congrArg e hj,congrArg e hi⟩

open scoped Classical in
theorem weight (a : Align G E) (S : Finset ℕ) (m : E → Matching r) :
    AssignWeight S E m = ∏ e, moebius (indS S) (a.raw m e) := by
  unfold AssignWeight
  rw [← a.index.prod_comp (fun e => alpha S (m e).size)]
  refine prod_congr rfl fun e _ => ?_
  rw [moebius_indS]
  rfl

theorem nonzero (a : Align G E) (S : Finset ℕ) (m₀ : E → Matching r)
    (h₀ : ValidAssignment S E m₀) (hc₀ : RealizesKn E m₀ N)
    (hcert : ∀ F : Finset (E → Matching r), m₀ ∈ F →
      (∀ m ∈ F, ValidAssignment S E m ∧ RealizesKn E m N) →
      (∑ m ∈ F, AssignWeight S E m) ≠ 0) :
    coeffTop G r S N ≠ 0 := by
  classical
  let _ := Fintype.ofFinite (E → Matching r)
  let F := univ.filter (fun m : E → Matching r => RealizesKn E m N)
  let F' := F.filter (ValidAssignment S E)
  have hn : (∑ m ∈ F', AssignWeight S E m) ≠ 0 :=
    hcert F' (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc₀⟩,h₀⟩)
      (fun m hm => ⟨(mem_filter.mp hm).2,(mem_filter.mp (mem_filter.mp hm).1).2⟩)
  have hsum : (∑ m ∈ F', AssignWeight S E m) = coeffTop G r S N := by
    calc
      _ = ∑ m ∈ F, AssignWeight S E m := by
        refine sum_subset (filter_subset _ _) ?_
        intro m hm hnot
        by_contra hne
        refine hnot (mem_filter.mpr ⟨hm,fun e => ?_⟩)
        exact prod_ne_zero_iff.mp hne e (mem_univ _)
      _ = coeffTop G r S N := by
        unfold coeffTop
        refine sum_bij (fun m _ => a.raw m) ?_ (fun _ _ _ _ h => a.raw_injective h) ?_
          (fun m _ => a.weight S m)
        · intro m hm
          exact mem_filter.mpr ⟨mem_univ _, (a.top_iff m N).mp (mem_filter.mp hm).2⟩
        · intro g hg
          obtain ⟨hl, hiso⟩ := (mem_filter.mp hg).2
          obtain ⟨m,rfl⟩ := a.of_loopless g hl
          exact ⟨m,mem_filter.mpr ⟨mem_univ _,(a.top_iff m N).mpr ⟨hl,hiso⟩⟩,rfl⟩
  exact hsum ▸ hn

end Align
end
end WLCert
