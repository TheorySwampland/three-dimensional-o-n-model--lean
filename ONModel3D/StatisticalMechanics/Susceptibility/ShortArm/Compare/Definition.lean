module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wire.Definition

/-! A fixed Laplace test can be read in the free box independently of
the exterior signs. The source does not use the empty coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare

open Filter ExternalField
open LeeYang (mean bias)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {S Λ : Finset Site} {b w : Profile N}

def Match (β : ℝ) (a j : Fin N) (h : ℝ) : Prop :=
  ∀ (S : Finset Site) (b : Profile N), (∀ x ∉ S, b x = 0) → (∀ x, b x a = 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 2*n ≤ r → r ≤ n^8 →
      ∀ (K : Type) [Fintype K] (w : Profile N) (J : K → ↥(box r) → ℝ),
        Wire.Data β a j h r w J →
        |mean (Wire.action β a (box r) w J) (fun σ => Real.exp (source (box r) b 0 σ)) -
          mean (ExternalField.action β (box r) (axial j h) 0)
            (fun σ => Real.exp (source (box r) b 0 σ))| ≤ ε

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare
end
