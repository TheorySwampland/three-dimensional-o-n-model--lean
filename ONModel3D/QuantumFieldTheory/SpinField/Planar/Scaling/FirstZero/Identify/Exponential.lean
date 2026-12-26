module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Exponential
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Window

/-! Split each real projection of a compactly supported vector test
into a difference of windows. Their magnetic norms control the absolute
value of the corresponding component evaluation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical Collision MeasureTheory

variable {μ : FieldLaw 2}

private theorem component_le (ω : Field 2) (i : Fin 2) (g : RealTest) :
    |ω (componentTest (N := 2) i g)| ≤ ‖magnetic ω g‖ := by
  fin_cases i
  · change |ω (componentTest 0 g)| ≤ ‖magnetic ω g‖
    simpa [magnetic] using Complex.abs_re_le_norm (magnetic ω g)
  · change |ω (componentTest 1 g)| ≤ ‖magnetic ω g‖
    simpa [magnetic] using Complex.abs_im_le_norm (magnetic ω g)

private theorem exp_component_sub (hm : RegularLaw μ) (i : Fin 2)
    {g h : RealTest} (hg : Window g) (hh : Window h) (t : ℝ) :
    Integrable (fun ω => Real.exp (|t| * |ω (componentTest (N := 2) i (g - h))|)) μ.toMeasure := by
  have ha : Valid ![g,h] := Fin.forall_fin_two.mpr ⟨hg,hh⟩
  refine (exp_integrable hm ha |t|).mono' (Real.continuous_exp.comp
    (continuous_const.mul (continuous_eval_const _).abs)).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
  rw [show componentTest (N := 2) i (g - h) = componentTest (N := 2) i g - componentTest (N := 2) i h by
    simp only [componentTest, map_sub], map_sub]
  exact (abs_sub _ _).trans (add_le_add (component_le ω i g) (component_le ω i h))

theorem integrable_eval (hm : RegularLaw μ) (f : SpinTest 2) (hf : HasCompactSupport (⇑f))
    (t : ℝ) : Integrable (fun ω => Real.exp |t * ω f|) μ.toMeasure := by
  let v (i : Fin 2) := componentTest (N := 2) i (projectTest (N := 2) i f)
  have h (i : Fin 2) :
      Integrable (fun ω => Real.exp (|2*t| * |ω (v i)|)) μ.toMeasure := by
    obtain ⟨g,k,hg,hk,he⟩ := decompose isOpen_univ (project_compact hf i) (Set.subset_univ _)
    unfold v
    rw [he]
    exact exp_component_sub hm i hg.1 hk.1 (2*t)
  refine ((h 0).add (h 1)).mono' (Real.continuous_exp.comp
    (continuous_const.mul (continuous_eval_const f)).abs).aestronglyMeasurable ?_
  filter_upwards with ω
  have he : ω f = ω (v 0) + ω (v 1) := by
    have he := congrArg ω (sum_component_project f)
    change ω (∑ i : Fin 2, v i) = ω f at he
    rw [Fin.sum_univ_two, map_add] at he
    exact he.symm
  rw [Real.norm_eq_abs, Real.abs_exp, he, abs_mul]
  have hb := mul_le_mul_of_nonneg_left (abs_add_le (ω (v 0)) (ω (v 1))) (abs_nonneg t)
  simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  rcases le_total |ω (v 0)| |ω (v 1)| with hle | hle
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (hb.trans ?_))
    exact (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) (abs_nonneg t)).trans_eq (by ring)
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (hb.trans ?_)) (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) (abs_nonneg t)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
