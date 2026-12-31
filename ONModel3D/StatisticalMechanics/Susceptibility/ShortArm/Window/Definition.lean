module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Definition
public import ONModel3D.StatisticalMechanics.ExternalField.Model

/-! One distinguished coordinate is left out of the window factors.
The other coordinates are tested with nonnegative real coefficients.
It suffices to find one box at each accuracy, separately for each factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window

open ExternalField (unit Profile fieldExpectation fieldResample windowTest windowSource)

variable {N : ℕ+}

def read (β : ℝ) (j : Fin N) (h : ℝ) (S : Finset Site) (b : Profile N)
    (R : ℕ) (τ : SpinConfiguration N) : ℝ :=
  fieldResample β (unit j) h (box R) (windowTest S b 0) τ

theorem read_eq (β : ℝ) (j : Fin N) (h : ℝ) (S : Finset Site) (b : Profile N)
    (R : ℕ) (τ : SpinConfiguration N) :
    read β j h S b R τ = fieldExpectation β (unit j) h (box R) (fun x => (τ x).val)
      (fun η => Real.exp (∑ x ∈ S, ∑ i, b x i * (fillRegion (box R) τ η x).val i)) := by
  simp only [read,fieldResample,windowTest,windowSource,ContinuousMap.coe_mk,Pi.zero_apply,
    zero_mul,sub_zero]

def Laplace (β : ℝ) (a j : Fin N) (h : ℝ) : Prop :=
  ∀ S : Finset Site, ∃ r : ℝ, 0 < r ∧ ∀ b : Profile N, (∀ x ∉ S, b x = 0) →
    (∀ x, b x a = 0) → (∀ x i, b x i ∈ Set.Icc 0 r) →
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ τ τ' : SpinConfiguration N,
      |read β j h S b R τ - read β j h S b R τ'| ≤ ε

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window
end
