module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Definition

/-! Uniform estimates on a family of smooth test functions over the time slab.
No derivatives in the parameter are required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Set

variable {ι Θ : Type} [Fintype ι] [DecidableEq ι]

def component (Z : Vector ι) (i : ι) : Scalar ι := fun s x => Z s x i

def slab (b : ℝ) := Icc (b / 2) b

structure Regular (b : ℝ) (a : Θ → Scalar ι) (Z : Θ → Vector ι) : Prop where
  space : ∀ θ s, s ∈ slab b → ContDiff ℝ 2 (a θ s)
  field : ∀ θ s, s ∈ slab b → ∀ i, ContDiff ℝ 1 (component (Z θ) i s)
  temporal : ∀ θ s, s ∈ slab b → ∀ x, DifferentiableAt ℝ (fun t => a θ t x) s
  temporalField : ∀ θ s, s ∈ slab b → ∀ x i, DifferentiableAt ℝ (fun t => Z θ t x i) s
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ s, s ∈ slab b → ∀ x,
    |dt (a θ) s x| ≤ C ∧ ∀ i,
      |Z θ s x i| ≤ C ∧ |dt (component (Z θ) i) s x| ≤ C ∧ ∀ j,
      |hess (a θ) s x i j| ≤ C ∧ |jac (Z θ) s x i j| ≤ C
  uniform : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ s t, s ∈ slab b → t ∈ slab b →
    ∀ x y, |t - s| + ‖y - x‖ ≤ δ →
      |dt (a θ) t y - dt (a θ) s x| ≤ ε ∧ ∀ i j,
        |hess (a θ) t y i j - hess (a θ) s x i j| ≤ ε ∧
        |jac (Z θ) t y i j - jac (Z θ) s x i j| ≤ ε

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
