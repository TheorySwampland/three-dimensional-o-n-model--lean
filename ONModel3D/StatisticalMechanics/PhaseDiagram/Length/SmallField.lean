module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The error of the linear approximation to a bounded logarithmic moment
is uniform in the probability law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory

theorem abs_log_integral_exp_div_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ} (hf : Measurable F)
    {M t : ℝ} (hM : ∀ x, |F x| ≤ M) (ht : 0 < t) (hs : t * M ≤ 1 / 4) :
    |Real.log (∫ x, Real.exp (t * F x) ∂μ) / t - ∫ x, F x ∂μ| ≤ t * M^2 := by
  have hi : Integrable F μ :=
    (integrable_const M).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hx (x : Ω) : |t * F x| ≤ t * M := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hM x) ht.le
  have he : Integrable (fun x => Real.exp (t * F x)) μ :=
    (integrable_const (Real.exp (t * M))).mono'
      (measurable_const.mul hf).exp.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hx x)))
  let Z := ∫ x, Real.exp (t * F x) ∂μ
  have hj : Real.exp (t * ∫ x, F x ∂μ) ≤ Z := by
    rw [← integral_const_mul]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (μ := μ) (f := fun x => t * F x) (ae_of_all _ fun _ => Set.mem_univ _) (hi.const_mul t) he
  have hp : 0 < Z := (Real.exp_pos _).trans_le hj
  have hl : (∫ x, F x ∂μ) ≤ Real.log Z / t := by
    rw [le_div_iff₀' ht]
    exact (Real.le_log_iff_exp_le hp).mpr hj
  have hu : Z ≤ ∫ x, (1 + (t * M)^2) + t * F x ∂μ := by
    refine integral_mono he ((integrable_const _).add (hi.const_mul t)) ?_
    intro x
    have hq : (t * F x)^2 ≤ (t * M)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx x) 2
    have h := Real.abs_exp_sub_one_sub_id_le
      ((hx x).trans (hs.trans (by norm_num : (1 : ℝ) / 4 ≤ 1)))
    change Real.exp (t * F x) ≤ 1 + (t * M)^2 + t * F x
    linarith only [(abs_le.mp h).2, hq]
  rw [integral_add (integrable_const _) (hi.const_mul t), integral_const, probReal_univ,
    one_smul, integral_const_mul] at hu
  rw [abs_of_nonneg (sub_nonneg.mpr hl), sub_le_iff_le_add, div_le_iff₀ ht]
  change Real.log Z ≤ _
  linarith only [Real.log_le_sub_one_of_pos hp, hu]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
