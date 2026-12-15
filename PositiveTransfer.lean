import TargetSeparation
import SharpTransfer
import WLTransferUniversal

namespace WLCert
open SimpleGraph HomIndist WLTransfer Finset

section
variable {V U : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {E : Finset (V × V)} {r : ℕ}

namespace Align

omit [Fintype V] in
theorem target_iff (a : Align G E) (m : E → Matching r) (J : SimpleGraph U) :
    RealizesGraph E m J.Adj ↔
    GexLoopless G (a.raw m) ∧
      Nonempty (gexGraph G (a.raw m) ≃g J) := by
  constructor
  · rintro ⟨π, hπ, hsur, hinj, hc⟩
    have he (x y) : π x = π y ↔ Quot.mk (gexRel G (a.raw m)) x = Quot.mk _ y :=
      (hπ x y).trans (a.slot_eq m x y).symm
    let f : GexV G (a.raw m) → U := Quot.lift π (fun x y h => (he x y).mpr (Quot.sound h))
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
    change J.Adj (f x) (f y) ↔ _
    constructor
    · intro hadj
      obtain ⟨hn, w, i, j, hi, hj⟩ := (hc _ _).mp hadj
      have hij : i ≠ j := fun h => hn (by rw [← hi, ← hj, h])
      exact ⟨fun h => hn (congrArg f h), Or.inl ⟨w,i,j,hij,hf hi,hf hj⟩⟩
    · rintro ⟨hn, hh⟩
      apply (hc _ _).mpr
      refine ⟨fun h => hn (hf h), ?_⟩
      rcases hh with ⟨w,i,j,_,hi,hj⟩ | ⟨w,i,j,_,hi,hj⟩
      · exact ⟨w,i,j,congrArg f hi,congrArg f hj⟩
      · exact ⟨w,j,i,congrArg f hj,congrArg f hi⟩
  · rintro ⟨hl, ⟨e⟩⟩
    let q := Quot.mk (gexRel G (a.raw m))
    refine ⟨fun x => e (q x), fun x y => e.injective.eq_iff.trans (a.slot_eq m x y), ?_, ?_, ?_⟩
    · intro u
      obtain ⟨z,rfl⟩ := e.surjective u
      obtain ⟨x,rfl⟩ := Quot.exists_rep z
      exact ⟨x,rfl⟩
    · intro w i j h
      exact Classical.byContradiction fun ne => hl w i j ne (e.injective h)
    · intro u v
      obtain ⟨x,rfl⟩ := e.surjective u
      obtain ⟨y,rfl⟩ := e.surjective v
      rw [e.map_adj_iff]
      constructor
      · intro h
        refine ⟨e.injective.ne h.ne, ?_⟩
        rcases h with ⟨_, ⟨w,i,j,_,hi,hj⟩ | ⟨w,i,j,_,hi,hj⟩⟩
        · exact ⟨w,i,j,congrArg e hi,congrArg e hj⟩
        · exact ⟨w,j,i,congrArg e hj,congrArg e hi⟩
      · rintro ⟨hne,w,i,j,hi,hj⟩
        have hij : i ≠ j := fun h => hne (by rw [← hi, ← hj, h])
        exact ⟨fun h => hne (congrArg e h), Or.inl ⟨w,i,j,hij,e.injective hi,e.injective hj⟩⟩

theorem nonzero_target (J : SimpleGraph U) (a : Align G E) (S : Finset ℕ) (m₀ : E → Matching r)
    (h₀ : ValidAssignment S E m₀) (hc₀ : RealizesGraph E m₀ J.Adj)
    (hcert : ∀ F : Finset (E → Matching r), m₀ ∈ F →
      (∀ m ∈ F, ValidAssignment S E m ∧ RealizesGraph E m J.Adj) →
      (∑ m ∈ F, AssignWeight S E m) ≠ 0) :
    coeffTarget G r S J ≠ 0 := by
  classical
  let _ := Fintype.ofFinite (E → Matching r)
  let F := univ.filter (fun m : E → Matching r => RealizesGraph E m J.Adj)
  let F' := F.filter (ValidAssignment S E)
  have hn : (∑ m ∈ F', AssignWeight S E m) ≠ 0 :=
    hcert F' (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc₀⟩,h₀⟩)
      (fun m hm => ⟨(mem_filter.mp hm).2,(mem_filter.mp (mem_filter.mp hm).1).2⟩)
  have hsum : (∑ m ∈ F', AssignWeight S E m) = coeffTarget G r S J := by
    calc
      _ = ∑ m ∈ F, AssignWeight S E m := by
        refine sum_subset (filter_subset _ _) ?_
        intro m hm hnot
        by_contra hne
        refine hnot (mem_filter.mpr ⟨hm,fun e => ?_⟩)
        exact prod_ne_zero_iff.mp hne e (mem_univ _)
      _ = coeffTarget G r S J := by
        unfold coeffTarget
        refine sum_bij (fun m _ => a.raw m) ?_ (fun _ _ _ _ h => a.raw_injective h) ?_
          (fun m _ => a.weight S m)
        · intro m hm
          exact mem_filter.mpr ⟨mem_univ _, (a.target_iff m J).mp (mem_filter.mp hm).2⟩
        · intro g hg
          obtain ⟨hl, hiso⟩ := (mem_filter.mp hg).2
          obtain ⟨m,rfl⟩ := a.of_loopless g hl
          exact ⟨m,mem_filter.mpr ⟨mem_univ _,(a.target_iff m J).mpr ⟨hl,hiso⟩⟩,rfl⟩
  exact hsum ▸ hn

end Align
end

theorem wide_of_clique {V I : Type} [Finite V] [Fintype I] {t : ℕ}
    (J : SimpleGraph V) (f : I → V) (hf : Function.Injective f)
    (hcl : ∀ x y, x ≠ y → J.Adj (f x) (f y)) (ht : t + 2 ≤ Fintype.card I) :
    ¬ TreewidthLE J t := by
  classical
  let e := Equiv.ofInjective f hf
  let ei := Fintype.equivFin I
  let iso : (⊤ : SimpleGraph (Fin (Fintype.card I))) ≃g J.induce (Set.range f) := {
    toEquiv := ei.symm.trans e
    map_rel_iff' := by
      intro x y
      change J.Adj (f (ei.symm x)) (f (ei.symm y)) ↔ _
      rw [top_adj]
      exact ⟨fun h => fun he => h.ne (by rw [he]),
        fun h => hcl _ _ (ei.symm.injective.ne h)⟩ }
  intro hw
  exact not_treewidthLE_top ht ((treewidthLE_congr iso t).mpr (hw.induce _))

/-- No assumptions on signs or divisibility, for every nonempty S in {1,...,r-1}. -/
theorem exact_positive {r k : ℕ} {S : Finset ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hS : S ⊆ range r) (hne : S.Nonempty) (h0 : 0 ∉ S) :
    IsLeast (dimensions r S k) (r * k + r - 1) := by
  let s := S.min' hne
  have hm : s ∈ S := min'_mem S hne
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (fun e => h0 (e ▸ hm))
  have hsr := mem_range.mp (hS hm)
  let d := r - s
  let L := (r + d - 1) / d
  let Δ := L * d - r
  obtain ⟨hrem, ⟨D, hw⟩, hirr, hsym, hcl, m, hv, hc, _, hall⟩ :=
    universal_beta_nonzero hk hs hsr hm (fun x hx => min'_le S x hx)
  let J : SimpleGraph (UnivW r k Δ) := {
    Adj := univAdj hrem
    symm := ⟨hsym⟩
    loopless := ⟨hirr⟩ }
  let E := pathEdges r k L
  let G := source E pathRank path_increases
  have tw : TreewidthLE G k := rooted_width D (fun _ _ h => h) hw
  let _ := rankOrder (pathRank (r := r) (k := k) (L := L))
  have a : Align G E := rank_align E pathRank path_increases
  have hn : coeffTarget G r S J ≠ 0 := by
    apply a.nonzero_target J S m hv hc
    intro F hF h
    exact ne_of_gt (lt_of_lt_of_le Int.zero_lt_one (hall F hF h))
  have hrS : r ∉ S := fun h => (lt_irrefl r) (mem_range.mp (hS h))
  refine ⟨((wlTransfer_rsLineGraph_bounds' r hr S hS).2 k (by omega)).1, ?_⟩
  rintro t ⟨_, ht⟩
  by_contra hlt
  have hwJ : ¬ TreewidthLE J t := by
    refine wide_of_clique J Sum.inl Sum.inl_injective hcl ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.succ_mul, Nat.mul_comm k]
    omega
  obtain ⟨n₁,n₂,H₁,H₂,hH,hd⟩ := separate_of_target hrS G tw J hwJ hn
  exact hd (ht n₁ n₂ H₁ H₂ hH)

end WLCert
