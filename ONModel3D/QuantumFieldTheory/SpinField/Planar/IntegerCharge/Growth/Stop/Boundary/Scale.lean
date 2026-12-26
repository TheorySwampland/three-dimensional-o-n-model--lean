module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower.Scale

/-! An axial reading at a fixed fraction of the outer radius.
The prefix used here still stops at R. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open NonGaussian Threshold
open Scaling.Endpoint (power power_pos)

variable {ν : State} {R r : ℕ}

theorem axial_away (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (hr : 1 ≤ r)
    (hrR : r ≤ 64*R) (hfar : R ≤ 4*r) :
    axial ν r ≤ 8 * Lower.axialFactor * prefixMaximum ν R / power R := by
  have h : (R : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hfar
  have hs : √(R : ℝ) ≤ 2 * √(r : ℝ) := by
    have h' := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 from (by norm_num)] at h'
  have hm : power R ≤ 8 * power r :=
    (mul_le_mul h hs (Real.sqrt_nonneg _) (by positivity)).trans_eq (by unfold power; ring)
  refine (Lower.axial_bound hν hR hr hrR).trans ?_
  rw [div_le_div_iff₀ (power_pos hr) (power_pos hR)]
  have hA := Lower.axialFactor_pos
  have hB := zero_lt_one.trans_le (one_le_prefixMaximum hν hR)
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
