import Mathlib
import HomIndist.Basic.Treewidth

/-! Keeping some edges while contracting others preserves the width bound. -/

namespace WLCert
open SimpleGraph HomIndist Finset Relation
variable {V : Type} {G : SimpleGraph V} {k : ℕ}

def contracted (A C : V → V → Prop) : SimpleGraph (Quot C) :=
  SimpleGraph.fromRel (fun a b => ∃ x y, A x y ∧ Quot.mk C x = a ∧ Quot.mk C y = b)

theorem contract_width [Finite V] (hw : TreewidthLE G k)
    {A C : V → V → Prop} (ha : ∀ x y, A x y → G.Adj x y)
    (hc : ∀ x y, C x y → G.Adj x y) : TreewidthLE (contracted A C) k := by
  classical
  obtain ⟨ι, hι, T, B, h⟩ := (treewidthLE_iff _ _).mp hw
  let q := Quot.mk C
  let B' := fun t => (B t).image q
  have liftMem {x : V} {t : ι} (hx : x ∈ B t) : q x ∈ B' t := mem_image_of_mem q hx
  have cover (a : Quot C) : ∃ t, a ∈ B' t := by
    obtain ⟨x,rfl⟩ := Quot.exists_rep a
    obtain ⟨t,ht⟩ := h.mem_bag x
    exact ⟨t,liftMem ht⟩
  refine (treewidthLE_iff _ _).mpr ⟨ι,hι,T,B',
    ⟨h.isTree,cover,?_,?_,fun t => card_image_le.trans (h.card_le t)⟩⟩
  · rintro a b ⟨_, ⟨x,y,hxy,rfl,rfl⟩ | ⟨x,y,hxy,rfl,rfl⟩⟩
    · obtain ⟨t,hx,hy⟩ := h.adj_mem_bag _ _ (ha x y hxy)
      exact ⟨t,liftMem hx,liftMem hy⟩
    · obtain ⟨t,hx,hy⟩ := h.adj_mem_bag _ _ (ha x y hxy)
      exact ⟨t,liftMem hy,liftMem hx⟩
  · intro a
    let U := {t | a ∈ B' t}
    have inside {x : V} (he : q x = a) {t : ι} (ht : x ∈ B t) : t ∈ U := by
      show a ∈ B' t
      rw [← he]
      exact liftMem ht
    have same (x : V) (hx : q x = a) (s t : U) (hs : x ∈ B s) (ht : x ∈ B t) :
        (T.induce U).Reachable s t := by
      have sub : {i | x ∈ B i} ⊆ U := fun _ hi => inside hx hi
      exact ((h.connected x).preconnected ⟨s,hs⟩ ⟨t,ht⟩).map (T.induceHomOfLE sub).toHom
    have chain (x y : V) (hxy : EqvGen C x y) : q x = a → ∀ s t : U,
        x ∈ B s → y ∈ B t → (T.induce U).Reachable s t := by
      induction hxy with
      | rel x y he =>
        intro hx s t hs ht
        have hy : q y = a := (Quot.sound he).symm.trans hx
        obtain ⟨i,hxi,hyi⟩ := h.adj_mem_bag _ _ (hc _ _ he)
        let m : U := ⟨i,inside hx hxi⟩
        exact (same x hx s m hs hxi).trans (same y hy m t hyi ht)
      | refl x => exact same x
      | symm x y he ih =>
        intro hy s t hs ht
        exact (ih ((Quot.eqvGen_sound he).trans hy) t s ht hs).symm
      | trans x y z he _ ih₁ ih₂ =>
        intro hx s t hs ht
        have hy : q y = a := (Quot.eqvGen_sound he).symm.trans hx
        obtain ⟨i,hi⟩ := h.mem_bag y
        let m : U := ⟨i,inside hy hi⟩
        exact (ih₁ hx s m hs hi).trans (ih₂ hy m t hi ht)
    obtain ⟨i,hi⟩ := cover a
    refine (connected_iff _).mpr ⟨fun s t => ?_,⟨⟨i,hi⟩⟩⟩
    obtain ⟨x,hs,hx⟩ := mem_image.mp (show a ∈ B' s from s.2)
    obtain ⟨y,ht,hy⟩ := mem_image.mp (show a ∈ B' t from t.2)
    exact chain x y (Quot.eqvGen_exact (hx.trans hy.symm)) hx s t hs ht

end WLCert
