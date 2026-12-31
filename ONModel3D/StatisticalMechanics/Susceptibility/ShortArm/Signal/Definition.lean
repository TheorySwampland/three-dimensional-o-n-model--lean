module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Beam.Definition

/-! One-site readings after a real wall and an imaginary axial
perturbation at one of its sites. The same comparison is used to
insert and to remove the wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal

open LeeYang
open Response (avg)

variable {I : Type*} [Fintype I] {N : ℕ+}

def Bound (a : Fin N) (H : (I → Spin N) → ℝ) : Prop :=
  ∀ j : Fin N, a ≠ j → ∀ S : Finset I, ∀ y ∈ S, ∀ b t : ℝ, |t| ≤ 1/4 →
    ∀ (x : I) (k : Fin N),
      ‖avg H (Beam.wall a j S b y t) (fun σ => (bias x k σ : ℂ)) - (mean H (bias x k) : ℂ)‖ ^ 2 ≤
        12 * (|b|+1)^2 * S.card * (∑ i ∈ S, mean H (fun σ => bias x a σ * bias i a σ))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal
end
