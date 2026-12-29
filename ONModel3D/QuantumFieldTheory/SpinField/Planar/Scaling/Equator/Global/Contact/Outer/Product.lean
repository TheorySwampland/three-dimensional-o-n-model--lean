module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A channel carrying the two records may have an arbitrarily small
trace error. Its action is needed only on a norm-bounded family of tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Topology Kronecker

variable {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  {I' J' : ι → Type*} [∀ i, Fintype (I' i)] [∀ i, Fintype (J' i)]
  [∀ i, DecidableEq (I' i)] [∀ i, DecidableEq (J' i)]

def pack {D E : Type*} {n : ℕ} (f : Fin n → Matrix D D ℝ) (g : Fin n → Matrix E E ℝ) :=
  ∑ j, f j ⊗ₖ g j

/-- Bounded products of a fixed length can be transferred to the
physical vacuum with both negative squares controlled from below. -/
def Products (l : Filter ι) (ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ)
    (G : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ n : ℕ, ∀ L : ℝ, 0 ≤ L → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in l, ∀ (f : Fin n → Matrix (I i) (I i) ℝ)
      (g : Fin n → Matrix (J i) (J i) ℝ),
      (∀ j, ‖f j‖ ≤ L) → (∀ j, ‖g j‖ ≤ L) →
      objective (ρ i) (product (ρ i)) t (pack f g) ≤ G t + ε

/-- Each test on the inner pair is replaced by a fixed-length sum
of products on the enlarged pair, at the given accuracy. -/
def Lift (l : Filter ι)
    (ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ)
    (σ : ∀ i, Matrix (I' i × J' i) (I' i × J' i) ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in l,
      ∀ X : Matrix (I i × J i) (I i × J i) ℝ, ‖X‖ ≤ K →
      ∃ (f : Fin n → Matrix (I' i) (I' i) ℝ) (g : Fin n → Matrix (J' i) (J' i) ℝ),
        (∀ j, ‖f j‖ ≤ L) ∧ (∀ j, ‖g j‖ ≤ L) ∧
        objective (ρ i) (product (ρ i)) t X ≤
          objective (σ i) (product (σ i)) t (pack f g) + ε

variable {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}
  {σ : ∀ i, Matrix (I' i × J' i) (I' i × J' i) ℝ} {G : ℝ → ℝ}

theorem Lift.test (h : Lift l ρ σ) (hp : Products l σ G) : Test l ρ G := by
  intro t ht K hK ε hε
  obtain ⟨n,L,hL,ha⟩ := h t ht K hK _ (half_pos hε)
  filter_upwards [ha,hp t ht n L hL _ (half_pos hε)] with i hu hb X hX
  obtain ⟨f,g,hf,hg,hd⟩ := hu X hX
  exact hd.trans ((add_le_add (hb f g hf hg) le_rfl).trans_eq
    (by rw [add_assoc,add_halves]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
