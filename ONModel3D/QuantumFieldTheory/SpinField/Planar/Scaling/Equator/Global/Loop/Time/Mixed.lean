module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! # Averaging locally integrable time samples

A bound on each translated unit interval gives joint integrability on
any bounded window. The estimate for the mean uses just one window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open MeasureTheory Set Filter

variable {J : ℝ → ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {C : ℝ}

private theorem mixed_unit (hm : Measurable (Function.uncurry J))
    (h : ∀ᵐ z ∂μ, ∀ t : ℝ, IntervalIntegrable (J z) volume t (t+1) ∧
      (∫ v in t..t+1, |J z v|) ≤ C*(1+|t|)) (t : ℝ) :
    Integrable (Function.uncurry J) (μ.prod (volume.restrict (Ioc t (t+1)))) := by
  have ht : t ≤ t+1 := le_add_of_nonneg_right zero_le_one
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [h] with z hz
    exact (hz t).1.1
  refine (integrable_const (C*(1+|t|))).mono'
    hm.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable ?_
  filter_upwards [h] with z hz
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [intervalIntegral.integral_of_le ht,Real.norm_eq_abs,Function.uncurry_apply_pair] using (hz t).2

private theorem mixed_joint (hm : Measurable (Function.uncurry J))
    (h : ∀ᵐ z ∂μ, ∀ t : ℝ, IntervalIntegrable (J z) volume t (t+1) ∧
      (∫ v in t..t+1, |J z v|) ≤ C*(1+|t|)) (a b : ℝ) :
    Integrable (Function.uncurry J) (μ.prod (volume.restrict (Ioc a b))) := by
  have hi (t : ℝ) : IntegrableOn (Function.uncurry J) (univ ×ˢ Ioc t (t+1)) (μ.prod volume) := by
    rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ]
    exact mixed_unit hm h t
  obtain ⟨n,hn⟩ := exists_nat_gt (b-a)
  have hj : IntegrableOn (Function.uncurry J) (univ ×ˢ Ioc a (a+n)) (μ.prod volume) := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,← Ioc_union_Ioc_eq_Ioc
        (le_add_of_nonneg_right (Nat.cast_nonneg n)) (le_add_of_nonneg_right zero_le_one),
        prod_union]
      exact ih.union (hi _)
  have hk := hj.mono_set (prod_mono (Subset.refl univ) (Ioc_subset_Ioc_right
    (by linarith only [hn] : b ≤ a+n)))
  rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hk

theorem mixed (hm : Measurable (Function.uncurry J))
    (h : ∀ᵐ z ∂μ, ∀ t : ℝ, IntervalIntegrable (J z) volume t (t+1) ∧
      (∫ v in t..t+1, |J z v|) ≤ C*(1+|t|)) (a b : ℝ) :
    IntervalIntegrable (fun v => ∫ z, J z v ∂μ) volume a b ∧
      (∫ v in a..b, (∫ z, J z v ∂μ)) = ∫ z, (∫ v in a..b, J z v) ∂μ := by
  refine ⟨⟨(mixed_joint hm h a b).integral_prod_right,
    (mixed_joint hm h b a).integral_prod_right⟩,?_⟩
  let w (u v : ℝ) := ∫ y in Ioc u v, ∫ z, J z y ∂μ
  have he (u v : ℝ) : w u v = ∫ z, (∫ y in Ioc u v, J z y) ∂μ :=
    (integral_integral_swap (f := J) (mixed_joint hm h u v)).symm
  simp only [intervalIntegral]
  exact (congrArg₂ (· - ·) (he a b) (he b a)).trans
    (integral_sub (mixed_joint hm h a b).integral_prod_left
      (mixed_joint hm h b a).integral_prod_left).symm

theorem mixed_bound (hm : Measurable (Function.uncurry J))
    (h : ∀ᵐ z ∂μ, ∀ t : ℝ, IntervalIntegrable (J z) volume t (t+1) ∧
      (∫ v in t..t+1, |J z v|) ≤ C*(1+|t|)) (t : ℝ) :
    (∫ v in t..t+1, |∫ z, J z v ∂μ|) ≤ C*(1+|t|) := by
  have ht : t ≤ t+1 := le_add_of_nonneg_right zero_le_one
  have hi := mixed_unit hm h t
  rw [intervalIntegral.integral_of_le ht]
  simp only [← Real.norm_eq_abs (∫ z, J z _ ∂μ)]
  refine (integral_mono hi.integral_prod_right.norm hi.norm.integral_prod_right
    (fun v => norm_integral_le_integral_norm _)).trans ?_
  simp only [Function.uncurry_apply_pair]
  rw [← integral_integral_swap (f := fun z v => ‖J z v‖) hi.norm]
  refine (integral_mono_ae hi.norm.integral_prod_left (integrable_const (C*(1+|t|))) ?_).trans ?_
  · filter_upwards [h] with z hz
    simpa only [intervalIntegral.integral_of_le ht,Real.norm_eq_abs,Function.uncurry_apply_pair] using (hz t).2
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
