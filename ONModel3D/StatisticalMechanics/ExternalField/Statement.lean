module

public import ONModel3D.StatisticalMechanics.ExternalField.Model

/-! The finite-volume estimates that identify the law of the components
orthogonal to a transverse axis. Every constant is uniform in the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+}

/-- Exponential decay along the free component, which dominates every
covariance of the other components. -/
def HasDecay (N : ℕ+) (β : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ a e : Fin N, a ≠ e → ∀ (Λ : Finset Site) (w A : Profile N), Admissible a e κ w A →
      ∀ x y : ↥Λ,
        0 ≤ LeeYang.mean (action β Λ w A) (fun η => (η x).val a * (η y).val a) ∧
        LeeYang.mean (action β Λ w A) (fun η => (η x).val a * (η y).val a) ≤
          C * Real.exp (-(c * length (x.val - y.val))) ∧
        ∀ j k : Fin N, j ≠ a → k ≠ a →
          |LeeYang.covariance (action β Λ w A) (fun η => (η x).val j) (fun η => (η y).val k)| ≤
            LeeYang.mean (action β Λ w A) (fun η => (η x).val a * (η y).val a)

/-- The same decay for first and second powers of the components. -/
def HasMixedDecay (N : ℕ+) (β : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ a e : Fin N, a ≠ e → ∀ (Λ : Finset Site) (w A : Profile N), Admissible a e κ w A →
      ∀ x y : ↥Λ, ∀ j k : Fin N, j ≠ a → k ≠ a →
        ∀ m ∈ Set.Icc 1 2, ∀ n ∈ Set.Icc 1 2,
          |LeeYang.covariance (action β Λ w A)
            (fun η => ((η x).val j)^m) (fun η => ((η y).val k)^n)| ≤
              C * Real.exp (-(c * length (x.val - y.val)))

/-- Sparse windows factorize up to a small error for each window. -/
def HasDecoupling (N : ℕ+) (β h : ℝ) : Prop :=
  ∀ a e : Fin N, a ≠ e → ∀ r : ℝ, 0 ≤ r → 16 * r ≤ h →
    ∀ (S : Finset Site) (z l : Profile N), IsWindow a r S z l → ∀ δ : ℝ, 0 < δ →
      ∃ m : ℝ, ∀ Λ T : Finset Site, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → m ≤ length (x-y)) →
        pressure β Λ (axial e h + ∑ x ∈ T, moved x z) (∑ x ∈ T, moved x l) -
            pressure β Λ (axial e h) 0 ≤
          ∑ x ∈ T, (gain β e h Λ (moved x z) (moved x l) + δ)

/-- A window far inside any free region has a common limiting gain `p`. -/
def IsLimitGain (β : ℝ) (e : Fin N) (h : ℝ) (z l : Profile N) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (Λ : Finset Site) (x : Site), move x (box R) ⊆ Λ →
    |gain β e h Λ (moved x z) (moved x l) - p| ≤ ε

def HasLimitGain (N : ℕ+) (β h : ℝ) : Prop :=
  ∀ a e : Fin N, a ≠ e → ∀ r : ℝ, 0 ≤ r → 16 * r ≤ h →
    ∀ (S : Finset Site) (z l : Profile N), IsWindow a r S z l →
      ∃ p : ℝ, IsLimitGain β e h z l p

/-- After averaging over translates, no exterior configuration raises the
conditional expectation of `F` above `α` by a fixed amount. -/
def IsUpper (β : ℝ) (e : Spin N) (h : ℝ) (F : C(SpinConfiguration N, ℝ)) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Λ A : Finset Site, A.Nonempty ∧ ∀ σ : SpinConfiguration N,
    ∑ x ∈ A, max 0 (fieldResample β e h Λ (F.comp ⟨_, continuous_shift x⟩) σ - α) ≤
      ε * A.card

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
