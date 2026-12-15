import WLTransferPath
import HomIndist.Basic.Treewidth

/-! Transfer the two explicit decompositions to the finite-tree definition of HomIndist. -/

namespace WLCert
open SimpleGraph HomIndist Finset

variable {V T : Type}

private theorem induced_chain (A : SimpleGraph T) (B : T → Finset V)
    (v : V) (R : T → T → Prop) (hs : ∀ x y, R x y → A.Adj x y)
    (hcov : ∃ t, v ∈ B t)
    (hpath : ∀ a b, v ∈ B a → v ∈ B b →
      Relation.ReflTransGen (fun i j => R i j ∧ v ∈ B i ∧ v ∈ B j) a b) :
    (A.induce {t | v ∈ B t}).Connected := by
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨a, ha⟩ := hcov
  refine ⟨⟨a, ha⟩, ?_⟩
  rintro ⟨b, hb⟩
  have h := hpath a b ha hb
  induction h with
  | refl => exact Reachable.refl _
  | @tail c d _ e ih =>
    exact (ih e.2.1).trans (Adj.reachable (show (A.induce {t | v ∈ B t}).Adj
      ⟨c, e.2.1⟩ ⟨d, hb⟩ from hs c d e.1))

section Parent
variable {R : V → V → Prop} (D : RootedTreeDecomp R T)

def parentGraph : SimpleGraph T where
  Adj x y := D.parent x = some y ∨ D.parent y = some x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => by
    have he : D.parent x = some x := h.elim id id
    exact lt_irrefl _ (D.depth_parent _ _ he)⟩

private theorem parentGraph_tree [Fintype T] : (parentGraph D).IsTree := by
  classical
  let A := parentGraph D
  have conn : A.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨D.root, fun x => ?_⟩
    suffices ∀ n y, D.depth y ≤ n → A.Reachable D.root y from this _ _ le_rfl
    intro n
    induction n with
    | zero =>
      intro y hy
      by_cases h : y = D.root
      · subst y
        exact Reachable.refl _
      obtain ⟨z, hz⟩ := D.parent_some_of_ne y h
      have := D.depth_parent _ _ hz
      omega
    | succ n ih =>
      intro y hy
      by_cases h : y = D.root
      · subst y
        exact Reachable.refl _
      obtain ⟨z, hz⟩ := D.parent_some_of_ne y h
      have := D.depth_parent _ _ hz
      exact (ih z (by omega)).trans (Adj.reachable (show A.Adj z y from Or.inr hz))
  let U := (univ : Finset T).erase D.root
  have hex (x : U) : ∃ p, D.parent x.val = some p :=
    D.parent_some_of_ne x.val (mem_erase.mp x.property).1
  choose par hpar using hex
  let f : U → A.edgeSet := fun x =>
    ⟨s(x.val, par x), A.mem_edgeSet.mpr (Or.inl (hpar x))⟩
  have haux (x y : T) (h : D.parent x = some y) : ∃ a : U, (f a).val = s(x,y) := by
    have hn : x ≠ D.root := by
      rintro rfl
      rw [D.parent_root] at h
      contradiction
    let a : U := ⟨x, mem_erase.mpr ⟨hn, mem_univ x⟩⟩
    have he : par a = y := Option.some.inj ((hpar a).symm.trans h)
    refine ⟨a, ?_⟩
    change s(x, par a) = s(x, y)
    rw [he]
  have onto : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases A.mem_edgeSet.mp he with h | h
      · obtain ⟨a, ha⟩ := haux x y h
        exact ⟨a, Subtype.ext ha⟩
      · obtain ⟨a, ha⟩ := haux y x h
        exact ⟨a, Subtype.ext (ha.trans Sym2.eq_swap)⟩
  have hcard := Nat.card_le_card_of_surjective f onto
  have hp : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨D.root⟩
  rw [Nat.card_eq_fintype_card (α := ↥U), Fintype.card_coe,
    show U.card = Fintype.card T - 1 by simp [U]] at hcard
  refine isTree_iff_connected_and_card.mpr ⟨conn,
    le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  change Nat.card A.edgeSet + 1 ≤ Nat.card T
  rw [Nat.card_eq_fintype_card (α := T)]
  omega

theorem rooted_width {G : SimpleGraph V} [Finite V] [Fintype T] {k : ℕ}
    (hG : ∀ x y, G.Adj x y → R x y) (hw : ∀ t, (D.bag t).card ≤ k + 1) :
    TreewidthLE G k := by
  refine ⟨T, inferInstance, parentGraph D, D.bag, parentGraph_tree D, D.cover_vert,
    fun x y h => D.cover_edge x y (hG x y h), ?_, hw⟩
  exact fun v => induced_chain _ D.bag v _ (fun _ _ h => h)
    (D.cover_vert v) (D.bag_connected v)

end Parent

theorem bip_width {r k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (BipV r k)}
    (hG : ∀ x y, G.Adj x y → bipAdj r k x y) : TreewidthLE G k := by
  let D := bipTreeDecomp r k
  let A : SimpleGraph (Unit ⊕ BipQ r k) := starGraph (.inl ())
  have hadj : ∀ x y, D.adjT x y → A.Adj x y := by
    rintro x y (⟨rfl, z, rfl⟩ | ⟨rfl, z, rfl⟩) <;> simp [A, starGraph_adj]
  refine ⟨_, inferInstance, A, D.bag, isTree_starGraph _, D.cover_vert,
    fun x y h => D.cover_edge x y (hG x y h), ?_, bipTreeDecomp_width r k hk⟩
  exact fun v => induced_chain _ D.bag v _ hadj (D.cover_vert v) (D.bag_connected v)

end WLCert
