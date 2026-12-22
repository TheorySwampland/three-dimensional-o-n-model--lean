module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Identity

/-! The finite occupation law with the initial vacuum divided out.
Its mass is the two-point function. The time at x is bounded by one
regardless of the number of returns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

open Filter MeasureTheory
open scoped ENNReal

variable {I E : Type}

def time (x : I) (h : History I) := max 0 (min 1 (1 - h 0 x))

theorem time_bound (x : I) (h : History I) : time x h ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem time_measurable (x : I) : Measurable (time x) :=
  measurable_const.max (measurable_const.min (measurable_const.sub
    ((measurable_pi_apply x).comp (measurable_pi_apply 0))))

theorem time_eq {h : History I} (h₀ : 0 ≤ h 0) (h₁ : h 0 ≤ 1) (x : I) :
    time x h = 1 - h 0 x := by
  rw [time,min_eq_right (sub_le_self _ (h₀ x)),max_eq_right (sub_nonneg.mpr (show h 0 x ≤ 1 from h₁ x))]

variable [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) (a b : I)

def law : Measure (History I) :=
  (ENNReal.ofReal (vacuum g 1))⁻¹ •
    (Walk.paths g a b (initial 1)).withDensity (fun h => ENNReal.ofReal (vacuum g (h 0)))

theorem total : law g a b Set.univ = ENNReal.ofReal (response g 1 a b) := by
  rw [law,smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,Walk.paths_stop g a b (initial 1) (continuous_vacuum g),
    Walk.stop_source g (h := initial 1) zero_le_one,response_eq,
    ENNReal.ofReal_div_of_pos (vacuum_pos g 1),div_eq_mul_inv,mul_comm]
  rfl

instance finite_law : IsFiniteMeasure (law g a b) :=
  ⟨by rw [total]; exact ENNReal.ofReal_lt_top⟩

theorem total_real : (law g a b).real Set.univ = response g 1 a b := by
  rw [Measure.real_def,total,ENNReal.toReal_ofReal (response_nonneg _ _ _ _)]

theorem read {f : History I → ℝ} (hf : Measurable f) (hn : ∀ h, 0 ≤ f h) :
    (∫ h, f h ∂law g a b) =
      (∫⁻ h, ENNReal.ofReal (vacuum g (h 0) * f h) ∂Walk.paths g a b (initial 1)).toReal /
        vacuum g 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable,
    law,lintegral_smul_measure,smul_eq_mul,lintegral_withDensity_eq_lintegral_mul _
      (f := fun h : History I => ENNReal.ofReal (vacuum g (h 0)))
      (((continuous_vacuum g).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)
      hf.ennreal_ofReal,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (vacuum_pos g 1).le,div_eq_mul_inv,mul_comm]
  simp only [Pi.mul_apply,ENNReal.ofReal_mul (vacuum_pos _ _).le]

omit [Fintype I] [DecidableEq I] in
theorem product_measurable (w : List I) :
    Measurable (fun h => (w.map fun x => time x h).prod) := by
  induction w with
  | nil => exact measurable_const
  | cons x w ih => exact (time_measurable x).mul ih

omit [Fintype I] [DecidableEq I] in
theorem product_nonneg (w : List I) (h : History I) :
    0 ≤ (w.map fun x => time x h).prod := by
  induction w with
  | nil => exact zero_le_one
  | cons x w ih => exact mul_nonneg (time_bound x h).1 ih

theorem moment_nonneg (w : List I) : 0 ≤ moment g a b w :=
  add_nonneg (marked_nonneg g zero_le_one le_rfl _ _ _) (marked_nonneg g zero_le_one le_rfl _ _ _)

theorem product_le (w : List I) :
    (∫ h, (w.map fun x => time x h).prod ∂law g a b) ≤ moment g a b w / vacuum g 1 := by
  rw [read g a b (product_measurable w) (product_nonneg w)]
  refine div_le_div_of_nonneg_right ?_ (vacuum_pos g _).le
  refine le_trans ?_ (ENNReal.toReal_ofReal (moment_nonneg g a b w)).le
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  rw [← identity]
  refine lintegral_mono_ae ?_
  filter_upwards [Walk.paths_bound g a b (h := initial 1) zero_le_one] with h hh
  have h₁ : h 0 ≤ 1 := hh.2
  simp only [time_eq hh.1 h₁]
  exact ENNReal.ofReal_le_ofReal ((mul_comm _ _).le.trans (marked_lower g hh.1 h₁ w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation
end
