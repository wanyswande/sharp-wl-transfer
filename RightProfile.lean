import Mathlib
import HomIndist.Basic.HomCount

/-! The right homomorphism profile determines every finite simple graph.
The argument uses only image counting and cancellation of a surjective homomorphism. -/
namespace WLCert
open SimpleGraph HomIndist Finset
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]

noncomputable def ontoPart (F : SimpleGraph V) (X : SimpleGraph U) (s : Finset U) : ℕ :=
  (univ.filter (fun f : F →g X => univ.image f = s)).card

private theorem split_image (F : SimpleGraph V) (X : SimpleGraph U) (s : Finset U) :
    ∑ t ∈ s.powerset, ontoPart F X t = homCount F (X.induce (s : Set U)) := by
  let M := univ.filter (fun f : F →g X => ∀ v, f v ∈ s)
  have he : ∀ f : F →g X, univ.image f ∈ s.powerset ↔ ∀ v, f v ∈ s := by
    intro f
    simp [image_subset_iff]
  calc
    _ = M.card := by
      unfold ontoPart
      simp only [M, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_ite_eq]
      simp only [he]
    _ = _ := by
      let e : ↥M ≃ (F →g X.induce (s : Set U)) := {
        toFun := fun f =>
          ⟨fun v => ⟨f.val v, (mem_filter.mp f.property).2 v⟩, fun {_ _} h => f.val.map_rel h⟩
        invFun := fun g => ⟨⟨fun v => (g v).val, fun {_ _} h => g.map_rel h⟩,
          mem_filter.mpr ⟨mem_univ _,fun v => (g v).property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      rw [homCount, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem right_profile_iso (F : SimpleGraph V) (G : SimpleGraph W)
    (h : ∀ (n : ℕ) (X : SimpleGraph (Fin n)), homCount F X = homCount G X) :
    Nonempty (F ≃g G) := by
  have hall (T : Type) [Fintype T] (X : SimpleGraph T) : homCount F X = homCount G X := by
    let e := Iso.map (Fintype.equivFin T) X
    exact (homCount_congr_right F e).trans ((h _ _).trans (homCount_congr_right G e).symm)
  have parts (s : Finset W) : ontoPart F G s = ontoPart G G s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have he := (split_image F G s).trans
        ((hall _ _).trans (split_image G G s).symm)
      have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.refl s)
      have hh : ∑ t ∈ s.powerset.erase s, ontoPart F G t =
          ∑ t ∈ s.powerset.erase s, ontoPart G G t := by
        refine sum_congr rfl fun t ht => ih t ?_
        obtain ⟨hts, ht⟩ := mem_erase.mp ht
        exact ⟨mem_powerset.mp ht, fun he' => hts (Subset.antisymm (mem_powerset.mp ht) he')⟩
      rw [← add_sum_erase _ _ hs, ← add_sum_erase _ (ontoPart G G) hs, hh] at he
      exact Nat.add_right_cancel he
  have pos : 0 < ontoPart F G univ := by
    rw [parts]
    refine card_pos.mpr ⟨SimpleGraph.Hom.id, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact image_id
  obtain ⟨f, hf⟩ := card_pos.mp pos
  have onto : Function.Surjective f := by
    intro w
    obtain ⟨v,_,he⟩ := mem_image.mp (show w ∈ univ.image f by
      rw [(mem_filter.mp hf).2]; exact mem_univ _)
    exact ⟨v, he⟩
  let pull : (G →g F) → (F →g F) := fun g => g.comp f
  have inj : Function.Injective pull := by
    intro a b h'
    ext w
    obtain ⟨v,rfl⟩ := onto w
    exact congrArg (fun p : F →g F => p v) h'
  have hp : Function.Bijective pull := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨inj, ?_⟩
    simpa only [homCount, Nat.card_eq_fintype_card] using (hall V F).symm
  obtain ⟨g,hg⟩ := hp.surjective SimpleGraph.Hom.id
  have left : Function.LeftInverse g f := fun v => congrArg (fun p : F →g F => p v) hg
  refine ⟨⟨Equiv.ofBijective f ⟨left.injective,onto⟩, ?_⟩⟩
  intro u v
  change G.Adj (f u) (f v) ↔ _
  exact ⟨fun h' => by simpa only [left u, left v] using g.map_rel h', fun h' => f.map_rel h'⟩

end WLCert
