module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Fourier

/-! Integrate the tilted secant inequality over the tangent frequency.
The two Gaussian normalizing factors retain the dimension dependence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {q : ℝ}

theorem gaussian_jensen (L : ℕ+) (hβ : 0 ≤ β) (hj : 0 < j) (hjm : j ≤ m)
    (w : C(Spin N,ℝ)) (x : C(Spin N,H)) :
    (m:ℝ)/j * (shift m j ^ (-((Module.finrank ℝ H : ℝ)/2)) * cost L w x β j (shift m j)) -
      ((m:ℝ)/j - 1) * ((2:ℝ)^(-((Module.finrank ℝ H : ℝ)/2)) * mass L β w) ≤
    cost L w x β m 1 := by
  have hm := hj.trans_le hjm
  have hq := shift_pos hjm hm
  have h₁ := (frequency_integrable L w x β hj hq).const_mul ((m:ℝ)/j)
  have h₂ := ((integrable_weight H two_pos).mul_const (mass L β w)).const_mul ((m:ℝ)/j-1)
  have h₃ := frequency_integrable L w x β hm one_pos
  have h := integral_mono (h₁.sub h₂) h₃ (fun z =>
    phase_jensen L β w (angle x z) hβ hj hjm (‖z‖^2))
  simp only [Pi.sub_apply] at h
  rw [integral_sub h₁ h₂, integral_const_mul,integral_const_mul,
    frequency_eq L w x β hj hq, integral_mul_const,gaussian_mass H two_pos,
    frequency_eq L w x β hm one_pos,Real.one_rpow] at h
  apply le_of_mul_le_mul_left _ (volumeFactor_pos H)
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
