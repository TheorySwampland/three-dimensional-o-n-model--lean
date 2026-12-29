module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Envelope.Definition

/-! Integrability of the majorant by the logarithmic substitution at zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Envelope

open MeasureTheory Set

private theorem weighted (C : ℝ) {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ => C / (t * ((-Real.log t)/2)^p))
      (Ioo 0 (Real.exp (-2))) := by
  let f := fun x : ℝ => Real.exp (-x)
  have hd (x : ℝ) (_ : x ∈ Ioi (2:ℝ)) : HasDerivWithinAt f (-f x) (Ioi 2) x :=
    ((Real.hasDerivAt_exp _).comp x (hasDerivAt_id' x).neg).hasDerivWithinAt.congr_deriv
      (by simp [f])
  have hi : InjOn f (Ioi 2) := fun x _ y _ h => neg_injective (Real.exp_injective h)
  have he : Ioo 0 (Real.exp (-2)) = f '' Ioi 2 := by
    ext t
    constructor
    · intro h
      refine ⟨-Real.log t,?_,?_⟩
      · have hu := Real.log_lt_log h.1 h.2
        rw [Real.log_exp] at hu
        exact show (2:ℝ) < -Real.log t by linarith
      · simp [f,Real.exp_log h.1]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (neg_lt_neg hx)⟩
  rw [he,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi]
  have ht := integrableOn_Ioi_rpow_of_lt (show -p < -1 by linarith)
    (by norm_num : (0:ℝ) < 2)
  refine IntegrableOn.congr_fun (ht.const_mul (C * (2:ℝ)^p)) ?_ measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := lt_trans (by norm_num : (0:ℝ) < 2) hx
  change C * 2^p * x^(-p) = |-f x| * (C / (f x * ((-Real.log (f x))/2)^p))
  have hf : 0 < f x := Real.exp_pos _
  rw [abs_neg,abs_of_pos hf,show Real.log (f x) = -x from Real.log_exp _,
    neg_neg,Real.div_rpow hx'.le (by norm_num),Real.rpow_neg hx'.le]
  field_simp

private theorem tail {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 1/t - 1/(1+t)) (Ioi a) := by
  have hi := integrableOn_Ioi_rpow_of_lt (show -(2:ℝ) < -1 by norm_num) ha
  apply hi.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := ha.trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
    (one_div_le_one_div_of_le ht' (by linarith))), Real.rpow_neg ht'.le, Real.rpow_two]
  field_simp
  linarith

theorem integrable {p : ℝ} (C : ℝ) (hp : 1 < p) : IntegrableOn (bound C p) (Ioi 0) := by
  have he := Real.exp_pos (-2)
  rw [← Ioc_union_Ioi_eq_Ioi he.le]
  apply IntegrableOn.union
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hr := (intervalIntegral.integrableOn_Ioo_rpow_iff
      (s := -(3:ℝ)/4) he).mpr (by norm_num)
    refine IntegrableOn.congr_fun ((hr.const_mul 2).add (weighted C hp)) ?_ measurableSet_Ioo
    intro x hx
    simp [bound,hx.2.le]
  · refine (tail he).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [bound,not_le_of_gt (mem_Ioi.mp hx)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Envelope
end
