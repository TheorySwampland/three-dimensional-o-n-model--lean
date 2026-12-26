module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Moment

/-! Pairing a window with itself gives factorial growth of the moments
of its squared magnetic norm. The resulting small quadratic exponential
moment controls every linear exponential moment of both windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision MeasureTheory
open NonGaussian.Long.Cone
open scoped ComplexConjugate

variable {μ : FieldLaw 2} {A : Source}

private theorem exp_square (hm : RegularLaw μ) (f : Label) :
    ∃ s : ℝ, 0 < s ∧ Integrable (fun ω => Real.exp (s * ‖magnetic ω f.val‖ ^ 2)) μ.toMeasure := by
  let X := fun ω : Field 2 => ‖magnetic ω f.val‖ ^ 2
  have hx : Measurable X := ((continuous_magnetic f.val).norm.pow 2).measurable
  let p (k : ℕ) := List.replicate k f
  let m (k : ℕ) := (table μ (p k) (p k)).re / (k.factorial : ℝ)
  have he (k : ℕ) : (fun ω => X ω ^ k) = fun ω =>
      (((List.replicate k f.val).map (magnetic ω)).prod *
        conj ((List.replicate k f.val).map (magnetic ω)).prod).re := by
    funext ω
    simp only [X,List.map_replicate,List.prod_replicate,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,norm_pow,Complex.ofReal_re,← pow_mul,Nat.mul_comm k 2]
  have hw (k : ℕ) := integrable_word hm.products (List.replicate k f.val) (List.replicate k f.val)
  have h : Kernel.Moments (μ.toMeasure.map X) m := by
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · exact (ae_map_iff hx.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun _ => sq_nonneg _)
    · intro k
      rw [integrable_map_measure (by fun_prop) hx.aemeasurable]
      change Integrable (fun ω => X ω ^ k) μ.toMeasure
      rw [he k]
      exact (hw k).re
    · intro k
      rw [integral_map hx.aemeasurable (by fun_prop)]
      simp only [m, mul_div_cancel₀ _ (by positivity : (k.factorial : ℝ) ≠ 0),
        table, p, List.map_replicate]
      rw [he k]
      exact integral_re (hw k)
  let C := max 1 (table μ [f] [f]).re
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have ht : Kernel.Tame m C := by
    refine ⟨1, fun k => ?_⟩
    have hb := hm.stable.bound (p k) (p k) hC.le (fun a ha b hb => by
      rw [List.eq_of_mem_replicate ha,List.eq_of_mem_replicate hb]
      exact le_max_right ..)
    rw [hm.stable.norm_eq, show (p k).length = k from List.length_replicate] at hb
    unfold m
    rw [abs_div, abs_of_nonneg (hm.stable.nonneg _ _), Nat.abs_cast, one_mul]
    exact (div_le_iff₀' (by positivity : (0 : ℝ) < k.factorial)).mpr hb
  obtain ⟨s,hs,hs'⟩ := exists_between (inv_pos.mpr hC)
  exact ⟨s,hs,(h.exp_integrable ht hC hs').comp_measurable hx⟩

private theorem exp_double (hm : RegularLaw μ) (f : Label) (r : ℝ) :
    Integrable (fun ω => Real.exp (2 * r * ‖magnetic ω f.val‖)) μ.toMeasure := by
  obtain ⟨s,hs,h⟩ := exp_square hm f
  refine (h.mul_const (Real.exp (r^2 / s))).mono'
    (Real.continuous_exp.comp (continuous_const.mul (continuous_magnetic f.val).norm)).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,Real.abs_exp,← Real.exp_add,Real.exp_le_exp]
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [mul_add,mul_div_cancel₀ _ hs.ne']
  nlinarith only [sq_nonneg (s * ‖magnetic ω f.val‖ - r)]

theorem exp_integrable (hm : RegularLaw μ) (ha : Valid A) (r : ℝ) :
    Integrable (fun ω => Real.exp (r * (‖magnetic ω (A 0)‖ + ‖magnetic ω (A 1)‖))) μ.toMeasure := by
  have h (i) := exp_double hm ⟨A i,ha i⟩ r
  refine ((h 0).add (h 1)).mono' (Real.continuous_exp.comp (continuous_const.mul
    ((continuous_magnetic (A 0)).norm.add (continuous_magnetic (A 1)).norm))).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,Real.abs_exp]
  rcases le_total (r * ‖magnetic ω (A 0)‖) (r * ‖magnetic ω (A 1)‖) with he | he
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith only [he]))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith only [he])) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
