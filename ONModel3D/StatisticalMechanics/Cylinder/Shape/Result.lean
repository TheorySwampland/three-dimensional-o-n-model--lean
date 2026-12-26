module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Scale
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Lower

/-! From the finite-volume pressure and stationary layer moments to the normalized ordinary trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem result (hβ : 0 < β) (hρ : 0 < ρ) (hp : Pressure N β ρ p c) (ho : Ordered N β) :
    Tendsto (fun L => C N L β p) widths (𝓝 (d N * c)) ∧ Asymptotic N β ρ :=
  pressure_limit hβ hρ hp (ho.lower hβ.le)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
