module

public import Mathlib.Data.Nat.Sqrt

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Quadratic

/-! The square root interaction cutoff is eventually smaller
than one coarse block, uniformly over a fixed finite collection
of positive spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Filter
open scoped Topology

theorem sqrt_room {b : ℕ} (hb : 1 < (b:ℝ)) (D g : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j in atTop,
      2 * Nat.sqrt (D*b^j) * (b * (g*(max 1 j)^2)) ≤ ⌊(b:ℝ)^j*r⌋₊ := by
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (inv_nonneg.mpr (zero_lt_one.trans hb).le) (inv_lt_one_of_one_lt₀ hb)).const_mul
      (4*(D:ℝ)*(b*g:ℝ)^2)
  rw [mul_zero] at hh
  filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds (pow_pos hr 2))] with j hj hj'
  rw [max_eq_right hj]
  have hs : (Nat.sqrt (D*b^j):ℝ)^2 ≤ (D:ℝ)*b^j := by exact_mod_cast Nat.sqrt_le' (D*b^j)
  rw [← mul_assoc,inv_pow,← div_eq_mul_inv,div_lt_iff₀ (pow_pos (zero_lt_one.trans hb) j)] at hj'
  apply Nat.le_floor
  push_cast
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = ((Nat.sqrt (D*b^j):ℝ)^2) * (4*(b*g:ℝ)^2*(j:ℝ)^4) := by ring
    _ ≤ ((D:ℝ)*b^j) * (4*(b*g:ℝ)^2*(j:ℝ)^4) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = ((4*(D:ℝ)*(b*g:ℝ)^2)*(j:ℝ)^4)*b^j := by ring
    _ ≤ (r^2*b^j)*b^j := mul_le_mul_of_nonneg_right hj'.le (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
