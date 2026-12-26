module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Mode
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
import Mathlib.Tactic

/-! Logarithmic normalization of the vacuum and the oscillator scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem width_pos (L : ℕ+) : (0 : ℝ) < L.val := Nat.cast_pos.mpr L.pos

theorem d_nonneg (N : ℕ+) : 0 ≤ d N :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast N.pos)) zero_le_two

theorem cN_pos (N : ℕ+) : 0 < cN N := by
  have h := Real.Gamma_pos_of_pos (half_pos (width_pos N))
  unfold cN
  positivity

theorem Z_pos (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) :
    0 < Z N L β r :=
  (div_pos_iff_of_pos_right (pow_pos (Vacuum.lead_pos N L β) _)).mp (theta_pos N hβ hL hr)

theorem H_eq (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) (p : ℝ) :
    H N L β r = D N L β p r - r * C N L β p := by
  change Real.log (Z N L β r / Vacuum.lead N L β ^ (r * L.val)) = _
  rw [Real.log_div (Z_pos N hβ hL hr).ne' (pow_pos (Vacuum.lead_pos N L β) _).ne',
    Real.log_pow, Nat.cast_mul, D, C]
  ring

theorem scale_pos (N L : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    0 < scale N L ρ r := by
  have := width_pos L
  have := cN_pos N
  unfold scale
  positivity

theorem log_scale (N L : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    Real.log (scale N L ρ r) = main N L ρ r := by
  have hp := cN_pos N
  have := width_pos L
  have hs : 0 < ρ * L.val / r := by positivity
  rw [scale, main, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hs _).ne', Real.log_rpow hs,
    Real.log_exp, Real.log_div one_ne_zero hp.ne', Real.log_one]
  ring

theorem log_ratio (N : ℕ+) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hL : Even L.val) (hr : 0 < r) :
    Real.log (theta N L β r / scale N L ρ r) = H N L β r - main N L ρ r := by
  rw [Real.log_div (theta_pos N hβ hL hr).ne' (scale_pos N L hρ hr).ne',
    log_scale N L hρ hr, H]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
