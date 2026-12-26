module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Axial

/-! The normalized heat trace at positive integer aspect ratio, with no dependence on the extensive pressure or the axial constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem Pressure.log_limit (h : Pressure N β ρ p c) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hlo : Lower N β) (hr : 0 < r) :
    Tendsto (fun L => H N L β r - main N L ρ r) widths (𝓝 0) := by
  have hc := ((h.axial hβ hρ hlo).sub_const (d N * c)).const_mul (r : ℝ)
  rw [sub_self, mul_zero] at hc
  simpa only [add_sub_cancel_right, sub_zero] using (h.remainder hβ hr).sub hc

theorem Pressure.asymptotic (h : Pressure N β ρ p c) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hlo : Lower N β) : Asymptotic N β ρ := by
  intro r hr
  have ht := (h.log_limit hβ hρ hlo hr).rexp
  rw [Real.exp_zero] at ht
  refine ht.congr' ?_
  filter_upwards [even] with L hL
  rw [← log_ratio N hβ hρ hL hr,
    Real.exp_log (div_pos (theta_pos N hβ hL hr) (scale_pos N L hρ hr))]

theorem pressure_limit (hβ : 0 < β) (hρ : 0 < ρ) (hp : Pressure N β ρ p c) (hlo : Lower N β) :
    Tendsto (fun L => C N L β p) widths (𝓝 (d N * c)) ∧ Asymptotic N β ρ :=
  ⟨hp.axial hβ.le hρ hlo, hp.asymptotic hβ.le hρ hlo⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
