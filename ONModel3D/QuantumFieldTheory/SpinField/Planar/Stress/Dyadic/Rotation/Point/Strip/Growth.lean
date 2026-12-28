module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Price

/-! # The logarithmic cost of uniform angular control -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Real (exp)

variable {N : ℝ}

theorem eps_le_one (hN : 2000 ≤ N) : seamCost N ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem shift_le (hN : 2000 ≤ N) : 2 * seamCost N ≤ shiftCost N := by
  have h : 1 ≤ N := by linarith only [hN]
  refine (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by
    linarith only [Real.add_one_le_exp 1]) (show 0 ≤ seamCost N from (Real.exp_pos _).le)).trans ?_
  rw [seamCost, shiftCost, ← Real.exp_add, Real.exp_le_exp]
  linarith only [decay_order hN (by decide : 20 < 21), one_le_pow₀ (n := 20) h]

theorem scaled_growth (hN : 2000 ≤ N) {C : ℝ} (hc : 0 ≤ C) (hh : 16 * (C+126) ≤ N) :
    exp (C * N^17) ≤ size N ∧
    2 * (exp (C * N^17) + seamCost N) / width N ≤ size N := by
  have h : 1 ≤ N := by linarith only [hN]
  have hs : 1 ≤ exp (C * N^17) := Real.one_le_exp_iff.mpr (by positivity)
  have hg : 4 * exp (C * N^17) * N^122 ≤ size N := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (show 4 ≤ exp 4 by linarith only [Real.add_one_le_exp 4]) (Real.exp_pos _).le)
      (pow_le_pow_left₀ (show 0 ≤ N by linarith only [h]) (show N ≤ exp N by
        linarith only [Real.add_one_le_exp N]) 122) (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_natCast_mul, size, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    linarith only [one_le_pow₀ (n := 17) h, le_self_pow₀ h (by decide : 17 ≠ 0),
      mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ N^17)]
  constructor
  · exact le_trans ((le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1 : ℝ) ≤ 4)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))) hg
  rw [width, div_inv_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hs, eps_le_one hN])
    (by positivity : 0 ≤ N^122)).trans hg

theorem trace_error (hN : 2000 ≤ N) :
    exp (-(N^9)) + exp (-(N^9)) ≤ exp (-(3*N^8)) := by
  have h : 1 ≤ N := by linarith only [hN]
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by
    linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [decay_order hN (by decide : 8 < 9), one_le_pow₀ (n := 8) h]

theorem chart_card (hN : 2000 ≤ N) :
    1 + ((band N).card : ℝ) ≤ exp (4*N^2) := by
  have h : 1 ≤ N := by linarith only [hN]
  linarith only [Real.add_one_le_exp (4*N^2), card N, one_le_pow₀ (n := 2) h]

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
