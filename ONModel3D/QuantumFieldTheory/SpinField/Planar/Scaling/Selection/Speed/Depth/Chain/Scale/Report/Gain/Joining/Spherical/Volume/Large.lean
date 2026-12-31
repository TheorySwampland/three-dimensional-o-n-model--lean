module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.IntegralBound

/-! For a global chart the loss consists of one fixed volume term and a logarithm of the chart diameter. This estimate does not require a lower bound for the distance to the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (center dist_center balls unitVolume unitVolume_pos)
variable {x : ι → Point 2} {t : ι → ℝ} {y : Point 2} {R : ℝ}

def cost (D R : ℝ) :=
  (8:ℝ)^3 * (R^3)⁻¹ * area.real univ +
    (4:ℝ)^3 * (3*(unitVolume*Real.log ((4*D+2)/2)) + unitVolume)

theorem cost_nonneg (hD : 0 ≤ D) (hR : 0 < R) : 0 ≤ cost D R := by
  have hm : 0 ≤ area.real univ := measureReal_nonneg
  have hl : 0 ≤ Real.log ((4*D+2)/2) := Real.log_nonneg (by linarith)
  have hv := unitVolume_pos
  unfold cost
  positivity

theorem large (hz : ‖z‖ = 1) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, a i ≤ unit (x i) * t i) (hR : 0 < R) (hD : 0 ≤ D) :
    Network.Volume.omega x t D ≤ 8^3 * total (chart z ∘ x) a R + cost D R := by
  rcases isEmpty_or_nonempty ι with h|h
  · rw [Network.Volume.omega_empty]
    exact add_nonneg (mul_nonneg (by norm_num) (nonneg ..)) (cost_nonneg hD hR)
  have ho := integral_bound hz ha ht hR hD
  have hm : 0 ≤ area.real univ := measureReal_nonneg
  have hl : 0 ≤ Real.log ((4*D+2)/2) := Real.log_nonneg (by linarith)
  have hv := unitVolume_pos
  have hs := nonneg (chart z ∘ x) a R
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ho
  have hc := cost_nonneg hD hR
  unfold cost at hc ⊢
  linarith only [ho,hc]

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
