module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Radius
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drift

/-! Both vacuum conclusions follow from relative finite pressure and a fixed-accuracy concentration estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law)

variable {μ ε : ℝ}

theorem Relative.radius (h : Relative N β ρ) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : Typical N β μ) :
    Tendsto (fun L => ∫ s, (‖layerMean s‖ - μ)^2 ∂law N L β) widths (𝓝 0) := by
  obtain ⟨K,hK⟩ := h.theta_le hβ.le hρ
  refine radius_of_deviation fun ε he => ?_
  have hu := (ht.slice he (layer_decay N hβ (half_pos he))).const_mul K
  rw [mul_zero] at hu
  refine squeeze_zero' (.of_forall (fun _ => measureReal_nonneg)) ?_ hu
  filter_upwards [hK 2 (by decide), even] with L h₀ hL
  rw [← mul_assoc]
  exact (vacuum_le_periodic hβ.le hL (r := 2) (by decide) rfl
    (measurable_deviation N L μ ε)).trans (mul_le_mul_of_nonneg_right h₀ measureReal_nonneg)

theorem Relative.log_limit (h : Relative N β ρ) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hlo : Lower N β) (hr : 0 < r) :
    Tendsto (fun L => H N L β r - main N L ρ r) widths (𝓝 0) := by
  have hd := (h.drift_limit hβ hρ hlo).const_mul (r : ℝ)
  rw [mul_zero] at hd
  simpa only [sub_add_cancel, add_zero] using (h.remainder hβ hr).add hd

theorem Relative.asymptotic (h : Relative N β ρ) (hβ : 0 < β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (ht : Typical N β μ) : Asymptotic N β ρ := by
  have ho := Ordered.of_radius hβ hμ (h.radius hβ hρ ht)
  intro r hr
  have hh := (h.log_limit hβ.le hρ (ho.lower hβ.le) hr).rexp
  rw [Real.exp_zero] at hh
  refine hh.congr' ?_
  filter_upwards [even] with L hL
  rw [← log_ratio N hβ.le hρ hL hr,
    Real.exp_log (div_pos (theta_pos N hβ.le hL hr) (scale_pos N L hρ hr))]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
