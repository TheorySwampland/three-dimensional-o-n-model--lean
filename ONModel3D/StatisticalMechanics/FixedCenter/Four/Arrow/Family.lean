module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Derivative

/-! Log strengths and edge counts form a finite-graph exponential family.
The logarithmic derivative of the tilted pressure is the edge slope,
and differentiation of a mean produces a covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

open Moderate.Exchange (tableGain one_le_tableRatio)

theorem deriv_Z (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t r : E → ℝ) (x : ℝ) :
    HasDerivAt (fun z => Z u v (scale J r z) t 1)
      (avg u v (scale J r x) t (load r) * Z u v (scale J r x) t 1) x := by
  have h := deriv_statistic (r := r) hJ x
    (fun z => moment_const u v (scale_nonneg hJ r z) t 1)
    (fun z => by simpa only [one_mul] using moment_load u v (scale_nonneg hJ r z) t r)
  simpa only [avg_const u v (scale_nonneg hJ r _) t, one_mul] using h

theorem deriv_F (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t r : E → ℝ) (x : ℝ) :
    HasDerivAt (fun z => F u v (scale J r z) t 1)
      (∑ e, mean u v (scale J r x) t e * r e) x := by
  have hz := (Z_pos u v (scale_nonneg hJ r x) t).ne'
  refine ((deriv_Z u v hJ t r x).log hz).congr_deriv ?_
  rw [mul_div_cancel_right₀ _ hz, avg_load u v (scale_nonneg hJ r x)]

omit [DecidableEq V] in
theorem gain_eq (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) :
    tableGain u v J t 1 = F u v J t 1 - F u v J 0 1 := by
  rw [F, F, Five.Angular.Z_zero, Z, Real.log_mul (Moderate.Coupling.tableSum_pos _).ne'
    (zero_lt_one.trans_le (one_le_tableRatio hJ _ _)).ne', add_sub_cancel_left]
  rfl

theorem deriv_gain (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t r : E → ℝ) (x : ℝ) :
    HasDerivAt (fun z => tableGain u v (scale J r z) t 1)
      (∑ e, slope u v (scale J r x) t e * r e) x := by
  have hg (z : ℝ) := gain_eq u v (scale_nonneg hJ r z) t
  simp_rw [hg]
  refine ((deriv_F u v hJ t r x).sub (deriv_F u v hJ 0 r x)).congr_deriv ?_
  simp only [slope, sub_mul, sum_sub_distrib]

theorem deriv_avg {r : E → ℝ} {f : Flow E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x : ℝ)
    (hf : ∀ z, moment u v (scale J r z) t f)
    (hg : ∀ z, moment u v (scale J r z) t (fun m => f m * load r m)) :
    HasDerivAt (fun z => avg u v (scale J r z) t f) (cov u v (scale J r x) t f (load r)) x := by
  have hz (z : ℝ) := (Z_pos u v (scale_nonneg hJ r z) t).ne'
  have hh := (deriv_statistic hJ x hf hg).div (deriv_Z u v hJ t r x) (hz x)
  refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z =>
    (mul_div_cancel_right₀ _ (hz z)).symm)).congr_deriv ?_
  unfold cov
  have hx := hz x
  field_simp

theorem deriv_mean (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t r : E → ℝ) (x : ℝ) (k : E) :
    HasDerivAt (fun z => mean u v (scale J r z) t k)
      (cov u v (scale J r x) t (fun m => total m k) (load r)) x :=
  deriv_avg hJ x (fun z => moment_total u v (scale_nonneg hJ r z) t k)
    (fun z => moment_total_load u v (scale_nonneg hJ r z) t r k)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
