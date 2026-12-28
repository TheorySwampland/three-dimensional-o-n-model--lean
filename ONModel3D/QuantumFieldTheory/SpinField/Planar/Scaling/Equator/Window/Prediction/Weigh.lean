module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Shift
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact Bayes update and pointwise control by the two old forecasts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open StatisticalMechanics.FixedCenter.Five.Heat
open MeasureTheory hiding pdf

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W W' : Ω → ι → ℝ}
    {X Y : Ω → ℝ} {A B : ℝ}

open Real

theorem Test.average (h : Test X A) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    |∫ ω, X ω ∂ν| ≤ A := by
  have hh := norm_integral_le_of_norm_le_const (μ := ν) (f := X) (C := A)
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.bound ω)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh

variable {S : Ω → ℝ} {i : ι} {b : ℝ}

theorem Update.pdf_step (u : Update W W' i S b) (ω : Ω) (z : ι → ℝ) :
    pdf 1 (W' ω) z =
      ratio b (z i) (S ω) * pdf 1 (W ω) z := by
  have he : W' ω i = W ω i + b*S ω := by rw [u.old,u.new,zero_add]
  rw [pdf_translate he (u.same ω),u.old,sub_zero]
  rfl

theorem Update.weigh (u : Update W W' i S b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (z : ι → ℝ) :
    mean μ W' X z * mean μ W (fun ω => ratio b (z i) (S ω)) z =
      mean μ W (fun ω => X ω * ratio b (z i) (S ω)) z := by
  apply mul_right_cancel₀ (density_pos μ u.before zero_lt_one z).ne'
  have he : mean μ W (fun ω => ratio b (z i) (S ω)) z * density μ W 1 z = density μ W' 1 z := by
    rw [mean_mul_density μ u.before]
    unfold density
    exact integral_congr_ae (.of_forall fun ω => (u.pdf_step ω z).symm)
  rw [mul_assoc, he, mean_mul_density μ u.after, mean_mul_density μ u.before]
  exact integral_congr_ae (.of_forall fun ω => by dsimp only; rw [u.pdf_step, mul_assoc])

private def err (b y s : ℝ) := ratio b y s - 1 - y*b*s

private theorem ratio_test (hS : Test S 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (y : ℝ) :
    Test (fun ω => ratio b y (S ω)) (mask y) := by
  refine ⟨?_, fun ω => ?_⟩
  · unfold ratio logRatio
    have := hS.meas
    fun_prop
  rw [abs_of_pos (show 0 < ratio b y (S ω) from exp_pos _)]
  exact (ratio_bound _ hb hb' (hS.bound ω)).2

private theorem err_test (hS : Test S 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (y : ℝ) :
    Test (fun ω => err b y (S ω)) (4*b^2*mask y^3) :=
  ⟨((ratio_test hS hb hb' y).meas.sub measurable_const).sub
    (measurable_const.mul hS.meas), fun ω => ratio_error _ hb hb' (hS.bound ω)⟩

private theorem expansion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Test X A) (hS : Test S 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (y : ℝ) :
    (∫ ω, X ω * ratio b y (S ω) ∂μ) =
      (∫ ω, X ω ∂μ) + (y*b)*(∫ ω, X ω*S ω ∂μ) + ∫ ω, X ω * err b y (S ω) ∂μ := by
  have hf := (hX.mul hS).const_mul (y*b)
  rw [← integral_const_mul, ← integral_add (hX.integrable μ) (hf.integrable μ),
    ← integral_add ((hX.add hf).integrable μ) (hX.prod μ (err_test hS hb hb' y))]
  exact integral_congr_ae (.of_forall fun ω => by unfold err; ring)

private theorem avg_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Test X A) (hS : Test S 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (y : ℝ) :
    |(∫ ω, X ω * ratio b y (S ω) ∂μ) -
      (∫ ω, X ω ∂μ) * (∫ ω, ratio b y (S ω) ∂μ)| ≤
      b * mask y^3 * (|∫ ω, X ω * S ω ∂μ| + A * |∫ ω, S ω ∂μ| + 8*b*A) := by
  have hA := (abs_nonneg _).trans (hX.average μ)
  have hf := expansion μ (show Test (fun _ : Ω => (1:ℝ)) 1 from
    ⟨measurable_const, fun _ => (abs_one).le⟩) hS hb hb' y
  simp only [one_mul,integral_const,probReal_univ,one_smul] at hf
  have hl : |y| ≤ mask y^3 := by
    have hw := one_le_mask y
    exact ((le_add_of_nonneg_left zero_le_one).trans (mask_ge y)).trans
      (le_self_pow₀ hw (by decide))
  rw [expansion μ hX hS hb hb' y,hf]
  let m := ∫ ω, X ω ∂μ
  let s := ∫ ω, S ω ∂μ
  let t := ∫ ω, X ω*S ω ∂μ
  let e := ∫ ω, err b y (S ω) ∂μ
  let f := ∫ ω, X ω * err b y (S ω) ∂μ
  change |m + y*b*t + f - m*(1+y*b*s+e)| ≤ _
  rw [show m + y*b*t + f - m*(1+y*b*s+e) = y*b*(t - m*s) + (f-m*e) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb]
  have hv := err_test hS hb hb' y
  have hv₁ : |t - m*s| ≤ |t| + A * |s| := (abs_sub _ _).trans
    (add_le_add le_rfl (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hX.average μ) (abs_nonneg _)))
  have hv₂ : |f - m*e| ≤ A*(4*b^2*mask y^3) + A*(4*b^2*mask y^3) := (abs_sub _ _).trans
    (add_le_add ((hX.mul hv).average μ) (by
      rw [abs_mul]
      exact mul_le_mul (hX.average μ) (hv.average μ) (abs_nonneg _) hA))
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hl hb) hv₁
    (abs_nonneg _) (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_mask y)) _) hb)) hv₂).trans_eq ?_
  change mask y^3 * b * (|t| + A * |s|) + _ = b * mask y^3 * (|t| + A * |s| + 8*b*A)
  ring

theorem Update.point (u : Update W W' i S b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Test X A) (hb : 0 ≤ b) (hb' : b ≤ 1) (z : ι → ℝ) :
    |mean μ W' X z - mean μ W X z| ≤ b * mask (z i)^4 *
      (|mean μ W (fun ω => X ω*S ω) z| + A * |mean μ W S z| + 8*b*A) := by
  let ν := post μ W 1 z
  have hν : IsProbabilityMeasure ν := probability_post μ u.before zero_lt_one z
  let p := mean μ W (fun ω => ratio b (z i) (S ω)) z
  have hp : (mask (z i))⁻¹ ≤ p := by
    change (mask (z i))⁻¹ ≤ ∫ ω, ratio b (z i) (S ω) ∂ν
    have hi := (ratio_test u.test hb hb' (z i)).integrable ν
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const (μ := ν) (mask (z i))⁻¹) hi
        (fun ω => (ratio_bound _ hb hb' (u.test.bound ω)).1)
  have he := avg_error ν hX u.test hb hb' (z i)
  have hw : 0 < mask (z i) := exp_pos _
  have ht := mul_le_mul_of_nonneg_left hp (abs_nonneg (mean μ W' X z - mean μ W X z))
  rw [← div_eq_mul_inv, ← abs_of_pos ((inv_pos.mpr hw).trans_le hp), ← abs_mul,
    sub_mul, show mean μ W' X z * p = _ from u.weigh μ X z] at ht
  refine ((div_le_iff₀ hw).mp ht).trans ((mul_le_mul_of_nonneg_right he hw.le).trans_eq ?_)
  unfold mean
  dsimp only [ν]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
