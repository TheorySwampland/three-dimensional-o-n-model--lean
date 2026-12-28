module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Leg

/-! A second radius v = u^(1/32) leaves a summable exponent both in
the two-ball error and in the angular estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

variable {Δ : ℝ}

variable {u : ℝ}

def farther (u : ℝ) : ℝ := u ^ (1/32:ℝ)

def gain (u : ℝ) : ℝ := u ^ (1/40:ℝ)

theorem shell_power_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun j => shellSize j ^ p) atTop (𝓝 0) := by
  simp only [shellSize_power]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hp)

theorem farther_pos (hu : 0 < u) : 0 < farther u := Real.rpow_pos_of_pos hu _

theorem farther_le (hu : 0 < u) (hu' : u ≤ 1) : farther u ≤ 1 :=
  Real.rpow_le_one hu.le hu' (by norm_num)

theorem gain_pos (hu : 0 < u) : 0 < gain u := Real.rpow_pos_of_pos hu _

theorem size_le_gain (hu : 0 < u) (hu' : u ≤ 1) : u ≤ gain u := by
  simpa only [gain, Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num : (1:ℝ)/40 ≤ 1)

theorem farther_div (hu : 0 < u) : u / farther u = u ^ (31/32:ℝ) := by
  rw [farther, show (31:ℝ)/32 = 1 - 1/32 by norm_num, Real.rpow_sub hu, Real.rpow_one]

theorem farther_eventually :
    ∀ᶠ j in atTop, 8*shellSize j ≤ farther (shellSize j) := by
  filter_upwards [(shell_power_zero (by norm_num : (0:ℝ) < 31/32)).eventually_le_const
    (by norm_num : (0:ℝ) < 1/8)] with j hj
  rw [← farther_div (shellSize_pos j), div_le_div_iff₀ (farther_pos (shellSize_pos j))
    (by norm_num : (0:ℝ) < 8)] at hj
  linarith

theorem pair_gain (hΔ : Δ < 3/4) (hu : 0 < u) (hu' : u ≤ 1) :
    farther u ^ (3-2*Δ) ≤ gain u := by
  rw [farther, ← Real.rpow_mul hu.le]
  exact Real.rpow_le_rpow_of_exponent_ge hu hu' (by linarith : (1:ℝ)/40 ≤ 1/32*(3-2*Δ))

theorem signal_gain (hΔ : Δ < 3/4) (hu : 0 < u) (hu' : u ≤ 1) :
    u ^ (-(Δ+3)) * (u / farther u) ^ (4/5:ℝ) * u^3 ≤ gain u := by
  rw [farther_div hu, ← Real.rpow_mul hu.le, ← Real.rpow_add hu, ← Real.rpow_natCast u 3,
    ← Real.rpow_add hu]
  unfold gain
  exact Real.rpow_le_rpow_of_exponent_ge hu hu' (by push_cast; linarith)

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
