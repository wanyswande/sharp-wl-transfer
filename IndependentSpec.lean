import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.NatCard

/- A separate statement of the question. No imports from WLTransfer or HomIndist. -/
namespace Review
variable {V W : Type}

def Small (F : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (T : Type) (_ : Finite T) (tree : SimpleGraph T) (bag : T → Finset V),
    tree.IsTree ∧
    (∀ v, ∃ t, v ∈ bag t) ∧
    (∀ u v, F.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
    (∀ v, (tree.induce {t | v ∈ bag t}).Connected) ∧
    (∀ t, (bag t).card ≤ k + 1)

noncomputable def MapsCount (F : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  Nat.card {f : V → W // ∀ u v, F.Adj u v → H.Adj (f u) (f v)}

def Agree (k : ℕ) (X : SimpleGraph V) (Y : SimpleGraph W) : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)), Small F k → MapsCount F X = MapsCount F Y

abbrev Cliques (r : ℕ) (H : SimpleGraph V) :=
  {p : Finset V // p.card = r ∧ ∀ u ∈ p, ∀ v ∈ p, u ≠ v → H.Adj u v}

def Transform [DecidableEq V] (r : ℕ) (S : Finset ℕ) (H : SimpleGraph V) :
    SimpleGraph (Cliques r H) where
  Adj p q := p.val ≠ q.val ∧ (p.val ∩ q.val).card ∈ S
  symm.symm _ _ h := ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

def Preserves (r : ℕ) (S : Finset ℕ) (k t : ℕ) : Prop :=
  ∀ (m n : ℕ) (X : SimpleGraph (Fin m)) (Y : SimpleGraph (Fin n)),
    Agree t X Y → Agree k (Transform r S X) (Transform r S Y)

def cutoff (r : ℕ) (S : Finset ℕ) (k : ℕ) : ℕ :=
  if 1 < k ∧ S.Nonempty ∧ S ≠ Finset.range r then r * (k + 1) - 1 else r - 1

end Review
