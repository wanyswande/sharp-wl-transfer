/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Treewidth.Shift
public import HomIndist.Treewidth.Glue
public import HomIndist.Treewidth.Star
public import HomIndist.Treewidth.Haven

/-!
# Treewidth duality: large treewidth gives a haven

We prove the hard direction of the treewidth duality theorem of Seymour and Thomas: a finite graph
of treewidth greater than `k` has a haven of order `k + 2`. The proof is Mazoit's
(arXiv:1309.2266), with his use of Menger's theorem replaced by an exchange argument
(`IsPartialDecomp.shift`).

* `exists_glue_of_not_touch` (Mazoit, Lemma 1): two partial decompositions with non-touching flaps
  `X` and `Y` combine into one whose flaps lie in the other flaps of the two.
* `exists_touching_hitting_family`: if `tw(G) > k`, a minimal up-closed family of sets meeting a
  flap of every partial decomposition consists of pairwise touching sets.
* `nonempty_haven_of_not_treewidthLE`: the haven sends a set `S` of at most `k + 1` vertices to the
  unique component of `G - S` in that family.
-/

@[expose] public section

namespace HomIndist

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- **Mazoit's lemma.** Partial decompositions with non-touching flaps `X` at `x` and `Y` at `y`
combine into a partial decomposition each of whose flaps lies in a flap of the first at a leaf
other than `x`, or of the second at a leaf other than `y`. -/
theorem exists_glue_of_not_touch {ι κ : Type} [Finite ι] [Finite κ] {T₁ : SimpleGraph ι}
    {T₂ : SimpleGraph κ} {W₁ : ι → Finset V} {W₂ : κ → Finset V}
    (hD₁ : IsPartialDecomp G Set.univ T₁ W₁ k) (hD₂ : IsPartialDecomp G Set.univ T₂ W₂ k)
    {x : ι} {y : κ} {X Y : Finset V} (hX : IsFlapAt T₁ W₁ k x X) (hY : IsFlapAt T₂ W₂ k y Y)
    (hXY : ¬ Touch G ↑X ↑Y) :
    ∃ (μ : Type) (_ : Finite μ) (T : SimpleGraph μ) (W : μ → Finset V),
      IsPartialDecomp G Set.univ T W k ∧ ∀ t Z, IsFlapAt T W k t Z →
        (∃ t₁ Z', t₁ ≠ x ∧ IsFlapAt T₁ W₁ k t₁ Z' ∧ Z ⊆ Z') ∨
          (∃ t₂ Z', t₂ ≠ y ∧ IsFlapAt T₂ W₂ k t₂ Z' ∧ Z ⊆ Z') := by
  classical
  -- the neighbourhood of `X` is a separator of size at most `k + 1`
  let N : Finset V := Finset.univ.filter fun v => v ∉ X ∧ ∃ a ∈ X, G.Adj a v
  have hXYdisj : ∀ v ∈ X, v ∉ Y := fun v hvX hvY => hXY (Or.inl ⟨v, hvX, hvY⟩)
  have hN : IsSeparator G X Y N := by
    refine ⟨fun v hv => (Finset.mem_filter.1 hv).2.1, fun v hv hvY => ?_, fun v hv => ?_⟩
    · obtain ⟨-, a, ha, hav⟩ := (Finset.mem_filter.1 hv).2
      exact hXY (Or.inr ⟨a, ha, v, hvY, hav⟩)
    · have : v ∈ X := by
        induction hv with
        | base ha _ => simpa using ha
        | @step u w _ huw hw ih =>
          by_contra hwX
          exact hw (by simpa [N] using ⟨hwX, u, ih, huw⟩)
      exact hXYdisj v this
  have hNk : N.card ≤ k + 1 := by
    obtain ⟨x', -, -, hsmall, hXeq⟩ := hD₁.leaf_of_isFlapAt hX
    refine (Finset.card_le_card fun v hv => ?_).trans hsmall
    obtain ⟨hvX, a, ha, hav⟩ := (Finset.mem_filter.1 hv).2
    obtain ⟨t, hat, hvt⟩ := hD₁.adj_mem_bag a v trivial trivial hav
    obtain rfl := hD₁.eq_of_mem_of_isFlapAt hX ha t hat
    by_contra h
    exact hvX (hXeq ▸ Finset.mem_sdiff.2 ⟨hvt, h⟩)
  -- a smallest separator
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (IsSeparator G X Y))
    Finset.card ⟨N, Finset.mem_filter.2 ⟨Finset.mem_univ _, hN⟩⟩
  rw [Finset.mem_filter] at hS
  replace hS := hS.2
  have hmin' : ∀ S', IsSeparator G X Y S' → S.card ≤ S'.card := fun S' h =>
    hmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hSk : S.card ≤ k + 1 := (hmin' N hN).trans hNk
  let R : V → Prop := fun v => ReachAvoid G ↑X ↑S v
  -- shift both decompositions
  obtain ⟨W₁', hD₁', hx', hflap₁⟩ := hD₁.shift hX hS hmin' hSk
  obtain ⟨W₂', hD₂', hy', hflap₂⟩ := hD₂.shift hY hS.symm
    (fun S' h => hmin' S' h.symm) hSk
  let P₂ : Set V := {v | R v ∨ v ∈ S}
  have hP₂ : P₂ ⊆ {v | ¬ ReachAvoid G ↑Y ↑S v} := by
    rintro v (hv | hv) hvY
    · exact hS.2.2.disjoint hv hvY
    · exact hvY.not_mem (by simpa using hv)
  obtain ⟨W₂'', hW₂'', hD₂'', hflap₂''⟩ := hD₂'.restrict hP₂
  have hRS : ∀ v, R v → v ∉ S := fun v hv h => hv.not_mem (by simpa using h)
  have hinter : {v | ¬ R v} ∩ P₂ ⊆ ↑S := by
    rintro v ⟨hv₁, hv₂ | hv₂⟩
    · exact absurd hv₂ hv₁
    · exact hv₂
  have hglue := hD₁'.glue hD₂'' (x := x) (y := y)
    (fun v hv => by rw [hx']; exact hinter hv)
    (fun v hv => (hW₂'' y v).2 ⟨by rw [hy']; exact hinter hv, hv.2⟩)
    (by rw [hx']; exact hSk)
    ((Finset.card_le_card (s := W₂'' y) (t := S) fun v hv => by
      have := ((hW₂'' y v).1 hv).1
      rwa [hy'] at this).trans hSk)
    (by
      intro u v huv
      by_cases hu : R u <;> by_cases hv : R v
      · exact Or.inr ⟨Or.inl hu, Or.inl hv⟩
      · by_cases hvS : v ∈ S
        · exact Or.inr ⟨Or.inl hu, Or.inr hvS⟩
        · exact absurd (ReachAvoid.step hu huv (by simpa using hvS)) hv
      · by_cases huS : u ∈ S
        · exact Or.inr ⟨Or.inr huS, Or.inl hv⟩
        · exact absurd (ReachAvoid.step hv huv.symm (by simpa using huS)) hu
      · exact Or.inl ⟨hu, hv⟩)
  have huniv : {v | ¬ R v} ∪ P₂ = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, P₂]
    tauto
  rw [huniv] at hglue
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine ⟨ι ⊕ κ, inferInstance, _, _, hglue.1, fun t Z hZ => ?_⟩
  rcases hglue.2 t Z hZ with ⟨t₁, -, h⟩ | ⟨t₂, -, h⟩
  · obtain ⟨hne, Z', hZ', hsub⟩ := hflap₁ t₁ Z h
    exact Or.inl ⟨t₁, Z', hne, hZ', hsub⟩
  · obtain ⟨Z'', hZ'', hsub''⟩ := hflap₂'' t₂ Z h
    obtain ⟨hne, Z', hZ', hsub⟩ := hflap₂ t₂ Z'' hZ''
    exact Or.inr ⟨t₂, Z', hne, hZ', hsub''.trans hsub⟩

variable (G k) in
/-- `𝓑` contains a flap of every partial decomposition of `G` of width `k`. -/
def HitsFlaps (𝓑 : Finset (Finset V)) : Prop :=
  ∀ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (W : ι → Finset V),
    IsPartialDecomp G Set.univ T W k → ∃ t Z, IsFlapAt T W k t Z ∧ Z ∈ 𝓑

/-- `𝓑` is closed under taking supersets. -/
def UpClosed (𝓑 : Finset (Finset V)) : Prop := ∀ Z ∈ 𝓑, ∀ Z', Z ⊆ Z' → Z' ∈ 𝓑

/-- If `tw(G) > k`, some up-closed family of pairwise touching sets meets a flap of every partial
decomposition of width `k`. -/
theorem exists_touching_hitting_family (h : ¬ TreewidthLE G k) :
    ∃ 𝓑 : Finset (Finset V), HitsFlaps G k 𝓑 ∧ UpClosed 𝓑 ∧
      ∀ X ∈ 𝓑, ∀ Y ∈ 𝓑, Touch G ↑X ↑Y := by
  classical
  have huniv : HitsFlaps G k Finset.univ := by
    intro ι _ T W hD
    by_contra hno
    simp only [not_exists, not_and] at hno
    exact h (hD.treewidthLE fun t Z hZ => hno t Z hZ (Finset.mem_univ _))
  obtain ⟨𝓑, h𝓑, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun 𝓑 => HitsFlaps G k 𝓑 ∧ UpClosed 𝓑) Finset.card
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, huniv, fun _ _ _ _ => Finset.mem_univ _⟩⟩
  obtain ⟨-, hhit, hup⟩ := Finset.mem_filter.1 h𝓑
  refine ⟨𝓑, hhit, hup, fun X hX Y hY => ?_⟩
  by_contra hXY
  -- shrink to minimal members
  have hminimal : ∀ X ∈ 𝓑, ∃ X₀ ∈ 𝓑, X₀ ⊆ X ∧ ∀ Z ∈ 𝓑, Z ⊆ X₀ → Z = X₀ := by
    intro X hX
    obtain ⟨X₀, hX₀, hX₀min⟩ := Finset.exists_min_image (𝓑.filter (· ⊆ X)) Finset.card
      ⟨X, Finset.mem_filter.2 ⟨hX, subset_rfl⟩⟩
    obtain ⟨hX₀𝓑, hX₀X⟩ := Finset.mem_filter.1 hX₀
    refine ⟨X₀, hX₀𝓑, hX₀X, fun Z hZ hZX₀ => ?_⟩
    exact Finset.eq_of_subset_of_card_le hZX₀
      (hX₀min Z (Finset.mem_filter.2 ⟨hZ, hZX₀.trans hX₀X⟩))
  -- a minimal member is the only member of `𝓑` among the flaps of some decomposition
  have hwitness : ∀ X₀ ∈ 𝓑, (∀ Z ∈ 𝓑, Z ⊆ X₀ → Z = X₀) →
      ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (W : ι → Finset V) (x : ι),
        IsPartialDecomp G Set.univ T W k ∧ IsFlapAt T W k x X₀ ∧
          ∀ t Z, IsFlapAt T W k t Z → Z ∈ 𝓑 → Z = X₀ := by
    intro X₀ hX₀ hX₀min
    have hup' : UpClosed (𝓑.erase X₀) := by
      intro Z hZ Z' hZZ'
      obtain ⟨hZX₀, hZ𝓑⟩ := Finset.mem_erase.1 hZ
      refine Finset.mem_erase.2 ⟨fun h => hZX₀ (hX₀min Z hZ𝓑 (h ▸ hZZ')), hup Z hZ𝓑 Z' hZZ'⟩
    have hnot : ¬ HitsFlaps G k (𝓑.erase X₀) := by
      intro hhit'
      have := hmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hhit', hup'⟩)
      have := Finset.card_erase_lt_of_mem hX₀
      omega
    simp only [HitsFlaps, not_forall, not_exists, not_and] at hnot
    obtain ⟨ι, hι, T, W, hD, hno⟩ := hnot
    obtain ⟨x, Z, hZ, hZ𝓑⟩ := hhit ι hι T W hD
    have hZX₀ : Z = X₀ := by
      by_contra hne
      exact hno x Z hZ (Finset.mem_erase.2 ⟨hne, hZ𝓑⟩)
    refine ⟨ι, hι, T, W, x, hD, hZX₀ ▸ hZ, fun t Z' hZ' hZ'𝓑 => ?_⟩
    by_contra hne
    exact hno t Z' hZ' (Finset.mem_erase.2 ⟨hne, hZ'𝓑⟩)
  obtain ⟨X₀, hX₀, hX₀X, hX₀min⟩ := hminimal X hX
  obtain ⟨Y₀, hY₀, hY₀Y, hY₀min⟩ := hminimal Y hY
  obtain ⟨ι, _, T₁, W₁, x, hD₁, hx, honly₁⟩ := hwitness X₀ hX₀ hX₀min
  obtain ⟨κ, _, T₂, W₂, y, hD₂, hy, honly₂⟩ := hwitness Y₀ hY₀ hY₀min
  have hXY₀ : ¬ Touch G ↑X₀ ↑Y₀ := fun h' =>
    hXY (h'.mono (Finset.coe_subset.2 hX₀X) (Finset.coe_subset.2 hY₀Y))
  obtain ⟨μ, hμ, T, W, hD, hflap⟩ := exists_glue_of_not_touch hD₁ hD₂ hx hy hXY₀
  obtain ⟨t, Z, hZ, hZ𝓑⟩ := hhit μ hμ T W hD
  rcases hflap t Z hZ with ⟨t₁, Z', hne, hZ', hsub⟩ | ⟨t₂, Z', hne, hZ', hsub⟩
  · have := honly₁ t₁ Z' hZ' (hup Z hZ𝓑 Z' hsub)
    exact hD₁.ne_of_isFlapAt hZ' hx hne this
  · have := honly₂ t₂ Z' hZ' (hup Z hZ𝓑 Z' hsub)
    exact hD₂.ne_of_isFlapAt hZ' hy hne this

/-- **Treewidth duality (Seymour–Thomas).** A finite graph of treewidth greater than `k` has a
haven of order `k + 2`. -/
theorem nonempty_haven_of_not_treewidthLE (h : ¬ TreewidthLE G k) : Nonempty (Haven G k) := by
  classical
  obtain ⟨𝓑, hhit, hup, htouch⟩ := exists_touching_hitting_family h
  -- every small `S` has a component of `G - S` in `𝓑`
  have hcomp : ∀ S : Finset V, S.card ≤ k + 1 → ∃ v, v ∉ S ∧ compAvoid G S v ∈ 𝓑 := by
    intro S hS
    obtain ⟨ι, hι, T, W, hD, hflap⟩ := exists_star_decomp (G := G) hS
    obtain ⟨t, Z, hZ, hZ𝓑⟩ := hhit ι hι T W hD
    obtain ⟨v, hv, rfl⟩ := hflap t Z hZ
    exact ⟨v, hv, hZ𝓑⟩
  choose r hr hr𝓑 using hcomp
  let region : Finset V → Set V := fun S =>
    if hS : S.card ≤ k + 1 then ↑(compAvoid G S (r S hS)) else ∅
  have hregion : ∀ S (hS : S.card ≤ k + 1), region S = ↑(compAvoid G S (r S hS)) :=
    fun S hS => by simp [region, hS]
  refine ⟨⟨region, fun S hS => ?_, fun S hS v hv => ?_, fun S S' hSS' hS' => ?_⟩⟩
  · rw [hregion S hS]
    exact connected_induce_compAvoid (hr S hS)
  · rw [hregion S hS] at hv
    exact not_mem_of_mem_compAvoid hv
  · have hS : S.card ≤ k + 1 := (Finset.card_le_card hSS').trans hS'
    rw [hregion S hS, hregion S' hS']
    let v' := r S' hS'
    have hv' : v' ∉ S := fun h => hr S' hS' (hSS' h)
    have hC₀ : compAvoid G S v' ∈ 𝓑 :=
      hup _ (hr𝓑 S' hS') _ (compAvoid_mono hSS' v')
    have heq := compAvoid_eq_of_touch (htouch _ hC₀ _ (hr𝓑 S hS))
    rw [← heq]
    exact Finset.coe_subset.2 (compAvoid_mono hSS' v')

end HomIndist
