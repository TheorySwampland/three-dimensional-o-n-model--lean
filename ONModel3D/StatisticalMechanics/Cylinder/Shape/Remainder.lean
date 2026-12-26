module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Normalization
import Mathlib.Tactic

/-! All aspect ratios have a common bound on the constant term, although each pressure limit is taken at fixed aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

def basic (N L : ℕ+) (r : ℕ) := d N * Real.log ((L.val : ℝ) / r)

theorem basic_double (N L : ℕ+) (hr : 0 < r) :
    basic N L (2*r) = basic N L r - d N * Real.log 2 := by
  have hl := width_pos L
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [basic, basic, Nat.cast_mul, Nat.cast_ofNat, Real.log_div hl.ne' (by positivity),
    Real.log_div hl.ne' hr'.ne', Real.log_mul (by norm_num) hr'.ne']
  ring

theorem main_sub_basic (N L : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    main N L ρ r - basic N L r =
      d N * Real.log ρ - Real.log (cN N) + d N * B r := by
  have hl := width_pos L
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [main, basic, Real.log_div (by positivity) hr'.ne', Real.log_div hl.ne' hr'.ne',
    Real.log_mul hρ.ne' hl.ne']
  ring

theorem Pressure.remainder (h : Pressure N β ρ p c) (hβ : 0 ≤ β) (hr : 0 < r) :
    Tendsto (fun L => H N L β r - main N L ρ r +
      r * (C N L β p - d N * c)) widths (𝓝 0) := by
  refine (h r hr).congr' ?_
  filter_upwards [even] with L hL
  rw [H_eq N hβ hL hr p, main]
  ring

theorem Pressure.bounded (h : Pressure N β ρ p c) (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    ∃ A : ℝ, ∀ r : ℕ, 0 < r → ∀ᶠ L in widths,
      |H N L β r - basic N L r + r * (C N L β p - d N * c)| ≤ A := by
  refine ⟨1 + |d N * Real.log ρ - Real.log (cN N)| + d N * B 1, fun r hr => ?_⟩
  have hh := (h.remainder hβ hr).abs
  rw [abs_zero] at hh
  filter_upwards [hh.eventually_le_const zero_lt_one] with L hl
  have he := main_sub_basic N L hρ hr
  have hu := mul_le_mul_of_nonneg_left (B_le hr) (d_nonneg N)
  have hl' := mul_nonneg (d_nonneg N) (B_nonneg hr)
  have h₀ := le_abs_self (d N * Real.log ρ - Real.log (cN N))
  have h₁ := neg_le_abs (d N * Real.log ρ - Real.log (cN N))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hl).1, he, hu, hl', h₁],
    by linarith only [(abs_le.mp hl).2, he, hu, h₀]⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
