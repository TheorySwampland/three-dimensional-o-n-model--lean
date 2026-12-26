module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Gaussian
import Mathlib.Tactic

/-! The heat-trace normalization converges to the transverse Gaussian coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Zoom

open MeasureTheory Set Filter Rotor Chart Direction
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+} {β ρ C b ε : ℝ} {r : ℕ}

open FixedCenter.Large.Radial

/-- The area and width factor introduced by the angular change of variables. -/
def size (N L : ℕ+) : ℝ := area N * Real.sqrt L.val ^ (N.val - 1)

/-- The coefficient of the rescaled angular integral. -/
def ratioTheta (N L : ℕ+) (β : ℝ) (r : ℕ) : ℝ := Shape.theta N L β r / size N L

theorem size_pos (N L : ℕ+) : 0 < size N L :=
  mul_pos area_pos (pow_pos (Chart.sqrt_pos L) _)

theorem theta_mul (N L : ℕ+) (β : ℝ) (r : ℕ) (x : ℂ) :
    (Shape.theta N L β r : ℂ) * x = ratioTheta N L β r • (size N L • x) := by
  rw [smul_smul, ratioTheta, div_mul_cancel₀ _ (size_pos N L).ne', Complex.real_smul]

theorem ratioTheta_limit (hρ : 0 < ρ) (hr : 0 < r) (hA : Shape.Asymptotic N β ρ) :
    Tendsto (fun L => ratioTheta N L β r) Shape.widths (𝓝 (multiplier N ρ r)) := by
  refine ((hA.normalized hρ hr).div_const (area N)).congr fun L => ?_
  rw [ratioTheta, size, div_div, mul_comm]

theorem ratioTheta_bound (hρ : 0 < ρ) (hr : 0 < r) (hA : Shape.Asymptotic N β ρ) :
    ∀ᶠ L in Shape.widths, ‖ratioTheta N L β r‖ ≤ multiplier N ρ r + 1 := by
  have h := (ratioTheta_limit hρ hr hA).norm
  rw [Real.norm_of_nonneg (multiplier_pos N hρ hr).le] at h
  exact (h.eventually_lt_const (lt_add_one _)).mono fun _ hu => hu.le

theorem ratioTheta_error (hρ : 0 < ρ) (hr : 0 < r) (hA : Shape.Asymptotic N β ρ)
    (he : 0 < ε) (X : ℝ) :
    ∀ᶠ L in Shape.widths, ‖ratioTheta N L β r - multiplier N ρ r‖ * X < ε := by
  have h := ((ratioTheta_limit hρ hr hA).sub_const (multiplier N ρ r)).norm.mul_const X
  rw [sub_self, norm_zero, zero_mul] at h
  exact h.eventually_lt_const he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Zoom
end
