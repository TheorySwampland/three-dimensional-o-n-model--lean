module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup

/-! The fourth power of the field unit is controlled by two mass
factors. Each narrow pair contributes one additional ratio of rates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open NonGaussian Scaling.Collision Split

variable {ν : State} {j : ℕ} {C : ℝ}

private theorem pay_ratio {R A M B t D U : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hC : 0 < C) (hB : 0 < B) (hd : 0 ≤ D) (hb : t^2 * M ≤ B) (hr : A / R ≤ D)
    (hu : R * U ≤ C * M^2 * A) : t^4 * U ≤ C * B^2 * D := by
  have h : U ≤ C * M^2 * D := by
    refine (mul_le_mul_iff_right₀ hR).mp (hu.trans ?_)
    rw [mul_comm R, mul_assoc (C * M^2)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mp hr) (by positivity)
  have hs : (t^2 * M)^2 ≤ B^2 := by
    rw [sq (t^2 * M), sq B]
    exact mul_le_mul hb hb (by positivity) hB.le
  calc
    t^4 * U ≤ t^4 * (C * M^2 * D) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * (t^2 * M)^2 * D := by ring
    _ ≤ C * B^2 * D := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le) hd

theorem pay (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) {i : ℕ} {B t d₀ U : ℝ}
    (hB : 0 < B) (hd : 0 ≤ d₀) (hb : t^2 * mass ν j ≤ B)
    (hi : rate ν j / rate ν i ≤ d₀)
    (hu : rate ν i * U ≤ C * mass ν j * amp ν j) :
    t^4 * U ≤ C * B^2 * d₀ := by
  refine pay_ratio (rate_pos hν i) (mass_pos hν j) hC hB hd hb hi (hu.trans_eq ?_)
  rw [← rate_mul hν j]
  ring

theorem pay_two (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) {i k : ℕ}
    {B t d₀ d₁ U : ℝ} (hB : 0 < B) (hd : 0 ≤ d₀) (he : 0 ≤ d₁)
    (hb : t^2 * mass ν j ≤ B) (hi : rate ν j / rate ν i ≤ d₀)
    (hk : rate ν j / rate ν k ≤ d₁)
    (hu : rate ν i * rate ν k * U ≤ C * (amp ν j)^2) :
    t^4 * U ≤ C * B^2 * d₀ * d₁ := by
  have hr := mul_le_mul hi hk (div_pos (rate_pos hν j) (rate_pos hν k)).le hd
  rw [div_mul_div_comm] at hr
  rw [mul_assoc (C * B^2)]
  refine pay_ratio (mul_pos (rate_pos hν i) (rate_pos hν k)) (mass_pos hν j)
    hC hB (mul_nonneg hd he) hb hr (hu.trans_eq ?_)
  rw [← rate_mul hν j]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
