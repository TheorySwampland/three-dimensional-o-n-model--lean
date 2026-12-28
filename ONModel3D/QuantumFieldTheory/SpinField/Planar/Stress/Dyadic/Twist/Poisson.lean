module

public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Controlling the boundary integral in Poisson–Jensen

If the logarithm of the modulus on the large circle is bounded above
by `M`, its absolute average is at most twice `M` minus the mean value.
The Poisson kernel differs from one by at most `4 / R` on the unit disk.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open Filter Function MeromorphicOn Metric Real Set
open scoped ComplexConjugate Topology

private theorem abs_kernel_sub_one {R : ℝ} {w z : ℂ} (hR : 2 ≤ R)
    (hw : ‖w‖ ≤ 1) (hz : z ∈ sphere (0 : ℂ) |R|) :
    |poissonKernel 0 w z - 1| ≤ 4 / R := by
  have hR' : 0 < R := by linarith
  have hn : ‖z‖ = R := by simpa [mem_sphere, abs_of_pos hR'] using hz
  have hd : R / 2 ≤ ‖z - w‖ := by
    linarith only [hn, hw, hR, norm_sub_norm_le z w]
  have hp : 0 < ‖z - w‖ := (half_pos hR').trans_le hd
  have he : (z + w) / (z - w) - 1 = 2 * w / (z - w) := by
    field_simp [norm_pos_iff.mp hp]
    ring
  rw [poissonKernel_eq_re_herglotzRieszKernel, comp_apply, herglotzRieszKernel_def,
    sub_zero, sub_zero, ← Complex.one_re, ← Complex.sub_re, he]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_ofNat, div_le_div_iff₀ hp hR']
  linarith only [hd, mul_le_mul_of_nonneg_right hw hR'.le]

theorem poisson_error {M R : ℝ} {w : ℂ} {g : ℂ → ℝ} (hR : 2 ≤ R)
    (hw : ‖w‖ ≤ 1) (hg : CircleIntegrable g 0 R) (hM : 0 ≤ M)
    (hm : ∀ z ∈ sphere (0 : ℂ) |R|, g z ≤ M) :
    |circleAverage (poissonKernel 0 w • g) 0 R - circleAverage g 0 R| ≤
      4 / R * (2 * M - circleAverage g 0 R) := by
  have hR' : 0 < R := by linarith
  have hw' : w ∉ sphere (0 : ℂ) |R| := by
    simp only [mem_sphere, dist_zero_right, abs_of_pos hR']
    linarith
  have hi := hg.continuousOn_smul (continuousOn_poissonKernel_sphere hw')
  have hj : CircleIntegrable (fun _ : ℂ => 2 * M) 0 R :=
    continuousOn_const.circleIntegrable'
  rw [← circleAverage_sub hi hg, ← Real.norm_eq_abs]
  refine norm_circleAverage_le_circleAverage_norm.trans ?_
  have he := @circleAverage_smul ℝ _ _ ℝ _ _ _ _ ((fun _ : ℂ => 2 * M) - g) 0 R (4 / R)
  rw [smul_eq_mul, circleAverage_sub hj hg, circleAverage_const] at he
  rw [← he]
  refine circleAverage_mono ?_ (hj.sub hg).const_smul ?_
  · simp only [Real.norm_eq_abs]
    exact (hi.sub hg).abs
  · intro z hz
    change ‖poissonKernel 0 w z * g z - g z‖ ≤ 4 / R * (2 * M - g z)
    rw [Real.norm_eq_abs, ← sub_one_mul, abs_mul]
    have h : |g z| ≤ 2 * M - g z := by
      rw [abs_le]
      constructor <;> linarith only [hm z hz, hM]
    exact mul_le_mul (abs_kernel_sub_one hR hw hz) h (abs_nonneg _) (by positivity)

theorem mean_lower {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 |R|)) (h0 : f 0 ≠ 0) :
    log ‖f 0‖ ≤ circleAverage (fun x => log ‖f x‖) 0 R := by
  rw [hf.circleAverage_log_norm h0]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : divisor f (closedBall 0 |R|) z = 0
  · simp [hz]
  have hm := (divisor f (closedBall 0 |R|)).supportWithinDomain hz
  have hn : z ≠ 0 := by
    rintro rfl
    apply hz
    rw [hf.meromorphicOn.divisor_apply hm,
      (hf _ hm).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0]
    simp
  have hh : 0 ≤ divisor f (closedBall 0 |R|) z :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z
  refine mul_nonneg (by exact_mod_cast hh) (log_nonneg ?_)
  rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hn)]
  simpa [mem_closedBall, abs_of_pos hR] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
