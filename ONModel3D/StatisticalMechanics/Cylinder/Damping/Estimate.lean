module

public import ONModel3D.StatisticalMechanics.Cylinder.Damping.Major
import Mathlib.Tactic

/-! Uniform Gaussian integral and exponentially small outer contribution
for every positive scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Damping

open MeasureTheory Real Filter
open scoped Topology

variable {N : ℕ+} {R c A : ℝ}

def cost (N : ℕ+) (c : ℝ) : ℝ := ∑' n, major N c n

theorem cost_pos (N : ℕ+) (hc : 0 < c) : 0 < cost N c :=
  (major_summable N hc).tsum_pos (fun n => (major_pos N c n).le) 0 (major_pos N c 0)

theorem estimate (N : ℕ+) (hc : 0 < c) (hR : 0 < R) :
    R^(N.val-1) * (∫ x, gaussian c R x ∂sphereLaw N) ≤ cost N c :=
  hasSum_le (band_integral N hc hR)
    ((band_sum R (integrable_gaussian N c R)).mul_left (R^(N.val-1)))
    (major_summable N hc).hasSum

theorem outside_pointwise (hc : 0 < c) (ha : 0 < A) {x : Spin N} (hx : A ≤ radius R x) :
    gaussian c R x ≤ exp (-(c/2) * A^2) * gaussian (c/2) R x := by
  rw [gaussian,gaussian,← exp_add,exp_le_exp]
  have he := (sq_le_sq₀ ha.le (ha.le.trans hx)).mpr hx
  linarith only [mul_le_mul_of_nonneg_left he hc.le]

theorem outside_le (N : ℕ+) (hc : 0 < c) (ha : 0 < A) (hR : 0 < R) :
    R^(N.val-1) * (∫ x in {x | A ≤ radius R x}, gaussian c R x ∂sphereLaw N) ≤
      exp (-(c/2) * A^2) * cost N (c/2) := by
  let S : Set (Spin N) := {x | A ≤ radius R x}
  have hm : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_radius N R).measurable
  have hi := integrable_gaussian N (c/2) R
  have hx := setIntegral_mono_on (integrable_gaussian N c R).integrableOn
    (hi.const_mul (exp (-(c/2) * A^2))).integrableOn hm
    (fun _ h => outside_pointwise hc ha h)
  rw [integral_const_mul] at hx
  refine (mul_le_mul_of_nonneg_left hx (pow_nonneg hR.le _)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hj : (∫ x in S, gaussian (c/2) R x ∂sphereLaw N) ≤
      ∫ x, gaussian (c/2) R x ∂sphereLaw N :=
    setIntegral_le_integral hi (ae_of_all _ fun _ => (exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left hj (pow_nonneg hR.le _)).trans
    (estimate N (half_pos hc) hR)

theorem decay (N : ℕ+) (hc : 0 < c) :
    Tendsto (fun A : ℝ => exp (-(c/2) * A^2) * cost N (c/2)) atTop (𝓝 0) := by
  have hs : Tendsto (fun A : ℝ => A^2) atTop atTop := tendsto_pow_atTop (by decide)
  have he := tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos hc)))
  simpa only [Function.comp_apply,zero_mul] using he.mul_const (cost N (c/2))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Damping
end
