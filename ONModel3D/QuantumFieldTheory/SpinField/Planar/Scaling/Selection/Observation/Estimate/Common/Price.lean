module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Price

/-! Exchange half of the radial decay for a power of the inner
cutoff on a tensor shell. The other half remains summable in the
index of the common partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical Cover Stress.Fixed
open Speed (spacing)

def instant (t : ℝ) (d : ℤ) := t + d + Real.log (1/1000)

def fee (A η : ℝ) :=
  ((1/1000:ℝ)⁻¹ ^ 4 + (4 * (1/1000:ℝ)⁻¹ ^ 3 * A) * (9:ℝ)^(η/2)) * Real.exp (η/2)

variable {d : ℤ} {s t η A : ℝ} {U : Raw} {m M k : ℕ} {z : Site} {c : Channel}

theorem fee_pos (hA : 0 < A) (η : ℝ) : 0 < fee A η := by
  unfold fee
  positivity

private theorem decay (hη : 0 < η) (hd : (k:ℝ) * interval ≤ |(d:ℝ)| + 1) :
    Real.exp (-η * |(d:ℝ)|) ≤
      Real.exp (-(η/2) * |(d:ℝ)|) * Real.exp (η/2) * Real.exp (-(η/2) * (k * interval)) := by
  rw [← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hd hη.le])

private theorem boundary (hs : 0 < s) (hη : 0 < η)
    (hd : Real.exp d ≤ 9 * s^2 ∨ 16 / s^2 ≤ Real.exp d) :
    Real.exp (-(η/2) * |(d:ℝ)|) ≤ (9:ℝ)^(η/2) * s^η := by
  have h₀ : Real.exp (-|(d:ℝ)|) ≤ 9 * s^2 := by
    rcases hd with hd|hd
    · exact (Real.exp_le_exp.mpr (neg_abs_le _)).trans hd
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hx := hd.trans (Real.exp_le_exp.mpr (le_abs_self _))
    have hu := (div_le_iff₀ (by positivity)).mp hx
    linarith
  have hu := Real.rpow_le_rpow (Real.exp_pos _).le h₀ (by positivity : 0 ≤ η/2)
  rw [← Real.exp_mul,Real.mul_rpow (by norm_num) (sq_nonneg _),
    ← Real.rpow_natCast_mul hs.le, Nat.cast_two, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
  rwa [show -(η / 2) * |(d:ℝ)| = -|(d:ℝ)| * (η / 2) by ring]

private theorem base_price (hs : 0 < s) (hη : 0 < η) (hA : 0 < A)
    (hU : Ward.price₃ U (instant t d) ≤ A)
    (hz : z ∈ offsets (spacing t) m M d) (hc : Active s d c) :
    radius (spacing t) d ^ 3 * length (spacing t) d c *
      prediction (observable (spacing t) U c) (reach t d) * Real.exp (-(η/2)*|(d:ℝ)|) ≤
      ((1/1000:ℝ)⁻¹ ^ 4 + (4 * (1/1000:ℝ)⁻¹ ^ 3 * A) * (9:ℝ)^(η/2)) *
        (price U (instant t d) + s^η) := by
  have hp := price_nonneg U (instant t d)
  have hr : 0 < radius (spacing t) d := lt_of_lt_of_le (spacing t).property (le_max_left ..)
  have h₀ : (0:ℝ) < 1/1000 := by norm_num
  rcases c with j | ⟨i,j⟩
  · rw [length,← pow_succ]
    refine (mul_le_of_le_one_right (mul_nonneg (by positivity) (prediction_nonneg _ _))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (abs_nonneg _)))).trans ?_
    exact (Ward.vector_price U j t h₀ hz).trans
      (mul_le_mul (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity)) hp (by positivity))
  have ht := (Ward.tensor_price U i j t h₀ hz).trans
    (mul_le_mul_of_nonneg_left hU (by positivity))
  rw [length,observable,mul_comm _ (4:ℝ),mul_assoc (4:ℝ)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) (boundary hs hη (hc i j rfl))
    (Real.exp_pos _).le (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul (le_add_of_nonneg_left (by positivity))
    (le_add_of_nonneg_left hp) (by positivity) (by positivity))
  ring

theorem physical_price (hs : 0 < s) (hη : 0 < η) (hA : 0 < A)
    (hU : Ward.price₃ U (instant t d) ≤ A)
    (hz : z ∈ offsets (spacing t) m M d) (hc : Active s d c)
    (hd : (k:ℝ) * interval ≤ |(d:ℝ)| + 1) :
    radius (spacing t) d ^ 3 * length (spacing t) d c *
      (prediction (observable (spacing t) U c) (reach t d) * Real.exp (-η*|(d:ℝ)|)) ≤
      fee A η * ((price U (instant t d) + s^η) * Real.exp (-(η/2) * (k * interval))) := by
  have hr : 0 < radius (spacing t) d := lt_of_lt_of_le (spacing t).property (le_max_left ..)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (decay hη hd)
    (mul_nonneg (mul_nonneg (by positivity) (length_pos ..).le) (prediction_nonneg _ _))).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (base_price hs hη hA hU hz hc) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  unfold fee
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
