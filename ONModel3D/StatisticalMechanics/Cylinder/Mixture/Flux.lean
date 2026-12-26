module

public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Coefficient

/-! The mixed opposite-layer mass is the ratio of three ordinary heat traces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture

open MeasureTheory Filter Real
open Shape (coefficient theta d B widths)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {r R M : ℕ} {ρ β A : ℝ}

def flux (N L : ℕ+) (β : ℝ) (r R M : ℕ) :=
  theta N L β M / (√(theta N L β r) * √(theta N L β R))

theorem flux_pos (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) : 0 < flux N L β r R M :=
  div_pos (Shape.theta_pos N hβ hL (middle_pos hr hM))
    (mul_pos (sqrt_pos.mpr (Shape.theta_pos N hβ hL hr))
      (sqrt_pos.mpr (Shape.theta_pos N hβ hL hR)))

theorem flux_limit (hA : Shape.Asymptotic N β ρ) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) :
    Tendsto (fun L => flux N L β r R M) widths
      (𝓝 (ZeroMode.mass N r R * exp (d N * (B M - (B r + B R) / 2)))) := by
  have hp := Shape.coefficient_pos N hρ hr
  have hq := Shape.coefficient_pos N hρ hR
  have hc := (hA.normalized hρ (middle_pos hr hM)).div
    ((hA.normalized hρ hr).sqrt.mul (hA.normalized hρ hR).sqrt)
    (mul_pos (sqrt_pos.mpr hp) (sqrt_pos.mpr hq)).ne'
  rw [coefficient_ratio N hρ hr hR hM] at hc
  refine hc.congr' ?_
  filter_upwards [Shape.even] with L hL
  have hr' := Shape.theta_pos N hβ hL hr
  have hR' := Shape.theta_pos N hβ hL hR
  have hP := Shape.width_pos L
  dsimp only [Pi.div_apply]
  rw [sqrt_div hr'.le, sqrt_div hR'.le, div_mul_div_comm, ← sq (√(_ ^ _)),
    sq_sqrt (by positivity), div_div_div_cancel_right₀ (by positivity)]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture
end
