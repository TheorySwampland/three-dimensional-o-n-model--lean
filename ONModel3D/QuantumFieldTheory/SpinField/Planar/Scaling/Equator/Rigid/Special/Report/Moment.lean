module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cumulant

/-! The two score cumulants are moments of centred scores. Keeping
the likelihood in every term also proves absolute integrability of
each product needed in a change of frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open MeasureTheory Stress.Fixed.Construction.Posterior

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {ν : ProbabilityMeasure Ω} {S : I → Ω → ℝ}
    {X Y Z : Ω → ℝ} {B : ℝ} {y : I → ℝ}

def dev (ν : ProbabilityMeasure Ω) (S : I → Ω → ℝ) (y : I → ℝ) (X : Ω → ℝ) :=
  fun ω => X ω - posterior ν S y X

theorem moment_integrable (hS : ∀ i, Measurable (S i)) (h : Bound ν S y X 1 B) :
    Integrable (fun ω => X ω * likelihood S y ω) ν.toMeasure := by
  refine h.integrable.mono (h.measurable.mul (measurable_likelihood hS y)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,pow_one,abs_abs]

private theorem expand {L : Ω → ℝ} (hL : Integrable L ν.toMeasure)
    (he : 0 < ∫ ω, L ω ∂ν.toMeasure) (Y : Ω → ℝ)
    (hX : Integrable (X * L) ν.toMeasure)
    (hY : Integrable (Y * L) ν.toMeasure)
    (hXY : Integrable (X * Y * L) ν.toMeasure) :
    let P := fun F : Ω → ℝ => (∫ ω, (F * L) ω ∂ν.toMeasure) / (∫ ω, L ω ∂ν.toMeasure)
    let f := fun ω => (X ω - P X) * (Y ω - P Y)
    Integrable (f * L) ν.toMeasure ∧ P f = P (X * Y) - P X * P Y := by
  intro P f
  have h₁ := hXY.sub (hX.const_mul (P Y))
  have h₂ := h₁.sub (hY.const_mul (P X))
  have h₃ := hL.const_mul (P X * P Y)
  have hf : f * L = (X*Y*L - (fun ω => P Y * (X*L) ω)) -
      (fun ω => P X * (Y*L) ω) + (fun ω => P X * P Y * L ω) := by
    funext ω
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,f]
    ring
  refine ⟨hf.symm ▸ h₂.add h₃,?_⟩
  change (∫ ω, (f * L) ω ∂ν.toMeasure) / _ = _
  rw [hf,integral_add' h₂ h₃,integral_sub' h₁ (hY.const_mul _),
    integral_sub' hXY (hX.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul]
  unfold P
  field_simp
  ring

theorem second (hS : ∀ i, Measurable (S i))
    (hX : Integrable (fun ω => X ω * likelihood S y ω) ν.toMeasure)
    (hY : Integrable (fun ω => Y ω * likelihood S y ω) ν.toMeasure)
    (hXY : Integrable (fun ω => (X * Y) ω * likelihood S y ω) ν.toMeasure) :
    Integrable (fun ω => (dev ν S y X * dev ν S y Y) ω * likelihood S y ω) ν.toMeasure ∧
      posterior ν S y (dev ν S y X * dev ν S y Y) =
        posterior ν S y (X*Y) - posterior ν S y X * posterior ν S y Y :=
  expand (X := X) (integrable_likelihood ν hS y) (evidence_pos ν hS y) Y hX hY hXY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
