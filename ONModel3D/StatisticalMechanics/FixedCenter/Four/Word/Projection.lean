module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Kernel
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Entropy

/-! A scalar transfer through the recorded radii. Only the reference law
needs a conditional integration formula. -/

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

structure Projects (μ : Measure Ω) (R : Ω → S) (θ : Ω → V → Circle)
    (χ : E → XY.Charge V) (A : S → E → ℝ) : Prop where
  record : Measurable R
  angle : Measurable θ
  rate : Measurable A
  nonneg : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ A (R ω) e
  integral : ∀ F : S → (V → Circle) → ℝ≥0∞, Measurable (Function.uncurry F) →
    (∫⁻ ω, F (R ω) (θ ω) ∂μ) =
      ∫⁻ ω, ∫⁻ y, F (R ω) y ∂law χ (A (R ω)) ∂μ

theorem normalize_moment {F : Ω → ℝ} (h : Moment μ F B) :
    Moment μ (fun ω => F ω - B) 0 := by
  apply Moment.of_integral
  · simp only [Real.exp_sub]
    exact h.integrable.div_const _
  simp only [Real.exp_sub, integral_div, Real.exp_zero]
  exact (div_le_one (Real.exp_pos B)).mpr h.integral_le

theorem entropy_test [IsProbabilityMeasure ν] (hD : Shift.Entropy ν μ D)
    {F : Ω → ℝ} (hF : Moment μ F B) (hi : Integrable F ν) :
    (∫ ω, F ω ∂ν) ≤ D + B := by
  have h := hD (normalize_moment hF) (hi.sub' (integrable_const B)) (ae_of_all _ fun _ => le_rfl)
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at h
  exact sub_le_iff_le_add.mp h

theorem Projects.transfer (g : Projects μ R θ χ A)
    {F G : S → (V → Circle) → ℝ}
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (h : ∀ ω, (∀ e, 0 ≤ A (R ω) e) → (∫⁻ y, ENNReal.ofReal (Real.exp (F (R ω) y)) ∂law χ (A (R ω))) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (G (R ω) y)) ∂law χ (A (R ω)))
    (hm : Moment μ (fun ω => G (R ω) (θ ω)) B) :
    Moment μ (fun ω => F (R ω) (θ ω)) B := by
  refine ⟨(hf.comp (g.record.prodMk g.angle)).aemeasurable, le_trans ?_ hm.bound⟩
  rw [g.integral (fun r y => ENNReal.ofReal (Real.exp (F r y))) hf.exp.ennreal_ofReal,
    g.integral (fun r y => ENNReal.ofReal (Real.exp (G r y))) hg.exp.ennreal_ofReal]
  exact lintegral_mono_ae (g.nonneg.mono h)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
