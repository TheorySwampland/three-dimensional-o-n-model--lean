module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Angle
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Limit
import Mathlib.Tactic

/-! The common endpoint of the field integration and the radial averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

def signal (L : ℕ+) (ρ : ℝ) (r : ℕ) (t : ℝ) :=
  ρ * r * L.val * t

structure Matching (N : ℕ+) (β ρ p : ℝ) (r : ℕ) (t z y : ℕ+ → ℝ) : Prop where
  small : Tendsto t widths (𝓝[>] 0)
  large : Tendsto (fun L => signal L ρ r (t L)) widths atTop
  field : Tendsto (fun L => z L - y L - d N * F r (t L)) widths (𝓝 0)
  direction : Tendsto
    (fun L => z L - Real.log (Z N L β r) - Real.log (Phi N (signal L ρ r (t L))))
    widths (𝓝 0)
  bulk : Tendsto (fun L => y L - (r : ℝ) * (L.val : ℝ)^3 * p - signal L ρ r (t L))
    widths (𝓝 0)

theorem log_signal (L : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    Real.log (signal L ρ r t) = Real.log (ρ * L.val / r) + 2 * Real.log r + Real.log t := by
  have := width_pos L
  rw [signal, Real.log_mul (by positivity) ht.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hρ.ne' (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul hρ.ne' (by positivity)]
  ring

theorem Matching.reduce {t z y : ℕ+ → ℝ} (h : Matching N β ρ p r t z y) :
    Tendsto (fun L => D N L β p r -
      (d N * (Real.log (signal L ρ r (t L)) + F r (t L)) - Real.log (cN N))) widths (𝓝 0) := by
  have h₀ := ((h.field.sub h.direction).add h.bulk).sub ((log_Phi_limit N).comp h.large)
  rw [sub_self, add_zero, sub_self] at h₀
  refine h₀.congr fun L => ?_
  simp only [Function.comp_apply, D]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
