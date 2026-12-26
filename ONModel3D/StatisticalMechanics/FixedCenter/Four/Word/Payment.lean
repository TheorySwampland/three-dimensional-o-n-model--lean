module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Projection

/-! The auxiliary contribution at one fixed record, including signed and complex tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory

variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  (χ : E → XY.Charge V) (ξ : J → XY.Charge V)
  {A : E → ℝ} {b : J → ℝ}

def payment (A : E → ℝ) (b : J → ℝ) : ℝ :=
  ∑ j, b j * auxiliary χ ξ A b (ξ j)

theorem auxiliary_abs_le (A : E → ℝ) (b : J → ℝ) (p : XY.Charge V) :
    |auxiliary χ ξ A b p| ≤ 1 := by
  unfold auxiliary
  rw [← integral_charge, ← Real.norm_eq_abs]
  have he : ∀ᵐ θ ∂auxiliaryLaw χ ξ A b, ‖XY.re (p θ)‖ ≤ 1 := by
    refine ae_of_all _ fun θ => ?_
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  simpa only [auxiliaryLaw, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const he

theorem payment_nonneg (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j) :
    0 ≤ payment χ ξ A b :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hb j) (auxiliary_nonneg χ ξ hA hb _)

theorem payment_abs_le (A : E → ℝ) (b : J → ℝ) :
    |payment χ ξ A b| ≤ ∑ j, |b j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (auxiliary_abs_le χ ξ A b _)

theorem auxiliary_test (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j)
    {f : (V → Circle) → ℝ} (hf : Continuous f) :
    (∫ θ, f θ ∂auxiliaryLaw χ ξ A b) - payment χ ξ A b ≤
      Real.log (∫ θ, Real.exp (f θ) ∂law χ A) := by
  have h₁ := Five.Change.Relative.of_ac (auxiliary_ac χ ξ A b)
    (auxiliary_llr_integrable χ ξ A b)
  have hm := Five.Change.Moment.log (ν := law χ A)
    (hf.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hi : Integrable f (auxiliaryLaw χ ξ A b) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [sub_le_iff_le_add]
  exact (h₁.variation hm hi (ae_of_all _ fun _ => le_rfl)).trans
    (add_le_add_right (auxiliary_entropy_le χ ξ hA hb) _)

theorem moment_payment (hA : ∀ e, 0 ≤ A e) (w : J → ℂ) :
    (∫ θ, Real.exp (complexScore ξ w θ) ∂law χ A) ≤
      Real.exp (payment χ ξ A (fun j => ‖w j‖)) := by
  refine (complex_moment_le χ ξ hA w).trans ?_
  exact (Real.log_le_iff_le_exp (angle_mean_pos χ ξ A _ 1)).mp
    (phase_log_le χ ξ hA (fun j => norm_nonneg (w j)) 1)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
