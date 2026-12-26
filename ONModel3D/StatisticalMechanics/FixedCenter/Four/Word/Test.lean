module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Transfer

/-! Entropy test for an arbitrary complex linear combination of angle words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram
open Five.Change (Moment)
open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  {μ ν : Measure Ω} {D B : ℝ} {R : Ω → S} {θ : Ω → V → Circle}
  {χ : E → XY.Charge V} {A : S → E → ℝ}
variable (g : Projects μ R θ χ A) (ξ : J → XY.Charge V) {w : S → J → ℂ}

omit [Fintype V] in
theorem complexScore_abs (w : J → ℂ) (y : V → Circle) :
    |complexScore ξ w y| ≤ ∑ j, ‖w j‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Circle.norm_coe, mul_one])

include g

theorem Projects.integrable_score (hw : Measurable w)
    (hi : ∀ j, Integrable (fun ω => ‖w (R ω) j‖) ν) :
    Integrable (fun ω => complexScore ξ (w (R ω)) (θ ω)) ν := by
  have h₁ := integrable_finsetSum Finset.univ fun j _ => hi j
  exact h₁.mono' ((measurable_complexScore ξ hw).comp
    (g.record.prodMk g.angle)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact complexScore_abs ξ _ _)

theorem Projects.integrable_payment {b : S → J → ℝ} (hb : Measurable b)
    (hi : ∀ j, Integrable (fun ω => b (R ω) j) ν) :
    Integrable (fun ω => payment χ ξ (A (R ω)) (b (R ω))) ν := by
  have h₁ := integrable_finsetSum Finset.univ fun j _ => (hi j).abs
  exact h₁.mono' ((measurable_payment χ ξ g.rate hb).comp g.record).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact payment_abs_le χ ξ _ _)

theorem Projects.normalized [IsProbabilityMeasure μ] (hw : Measurable w) :
    Moment μ (fun ω => complexScore ξ (w (R ω)) (θ ω) -
      payment χ ξ (A (R ω)) (fun j => ‖w (R ω) j‖)) 0 := by
  let P (r : S) := payment χ ξ (A r) (fun j => ‖w r j‖)
  let F (r : S) (y : V → Circle) := complexScore ξ (w r) y - P r
  have hm : Measurable P := measurable_payment χ ξ g.rate (measurable_modulus hw)
  have hf : Measurable (Function.uncurry F) :=
    (measurable_complexScore ξ hw).sub (hm.comp measurable_fst)
  refine g.compare (F := F) (G := fun _ _ => 0) hf measurable_const
    (fun r => (continuous_complexScore ξ _).sub continuous_const)
    (fun _ => continuous_const) ?_ (Moment.zero _)
  intro ω hA
  simp only [F, Real.exp_sub, integral_div, Real.exp_zero, integral_const, probReal_univ, one_smul]
  exact (div_le_one (Real.exp_pos _)).mpr (moment_payment χ ξ hA _)

theorem Projects.test [IsProbabilityMeasure μ] (hD : Shift.Entropy ν μ D)
    (hw : Measurable w) (hi : ∀ j, Integrable (fun ω => ‖w (R ω) j‖) ν) :
    (∫ ω, complexScore ξ (w (R ω)) (θ ω) ∂ν) ≤
      D + ∫ ω, payment χ ξ (A (R ω)) (fun j => ‖w (R ω) j‖) ∂ν := by
  have hs := g.integrable_score ξ hw hi
  have hp := g.integrable_payment ξ (measurable_modulus hw) hi
  have h := hD (g.normalized ξ hw) (hs.sub' hp) (ae_of_all _ fun _ => le_rfl)
  rw [integral_sub hs hp] at h
  exact sub_le_iff_le_add.mp h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
