module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Table

/-! Third centred moment, and a common formula for both admissible
orders of the measured posterior response. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory Stress.Fixed.Construction.Posterior
open Stress.Shear.Net.Law (Table)

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {ν : ProbabilityMeasure Ω} {S : I → Ω → ℝ}
    {X Y Z : Ω → ℝ} {y : I → ℝ}

theorem third (hS : ∀ i, Measurable (S i))
    (hX : Integrable (fun ω => X ω * likelihood S y ω) ν.toMeasure)
    (hY : Integrable (fun ω => Y ω * likelihood S y ω) ν.toMeasure)
    (hZ : Integrable (fun ω => Z ω * likelihood S y ω) ν.toMeasure)
    (hXY : Integrable (fun ω => (X * Y) ω * likelihood S y ω) ν.toMeasure)
    (hXZ : Integrable (fun ω => (X * Z) ω * likelihood S y ω) ν.toMeasure)
    (hYZ : Integrable (fun ω => (Y * Z) ω * likelihood S y ω) ν.toMeasure)
    (hXYZ : Integrable (fun ω => (X * Y * Z) ω * likelihood S y ω) ν.toMeasure) :
    let P := posterior ν S y
    let f := dev ν S y X * dev ν S y Y * dev ν S y Z
    Integrable (fun ω => f ω * likelihood S y ω) ν.toMeasure ∧
      P f = P (X*Y*Z) - P (X*Y)*P Z - P (X*Z)*P Y - P (Y*Z)*P X + 2 * P X * P Y * P Z := by
  intro P f
  let L := likelihood S y
  have hL := integrable_likelihood ν hS y
  have he := evidence_pos ν hS y
  have h₁ := hXYZ.sub (hXY.const_mul (P Z))
  have h₂ := h₁.sub (hXZ.const_mul (P Y))
  have h₃ := h₂.sub (hYZ.const_mul (P X))
  have h₄ := h₃.add (hX.const_mul (P Y * P Z))
  have h₅ := h₄.add (hY.const_mul (P X * P Z))
  have h₆ := h₅.add (hZ.const_mul (P X * P Y))
  have h₇ := hL.const_mul (P X * P Y * P Z)

  have hf : (fun ω => f ω * likelihood S y ω) =
      (fun ω => (X * Y * Z) ω * L ω) -
      (fun ω => P Z * ((X * Y) ω * L ω)) -
      (fun ω => P Y * ((X * Z) ω * L ω)) -
      (fun ω => P X * ((Y * Z) ω * L ω)) +
      (fun ω => P Y * P Z * (X ω * L ω)) +
      (fun ω => P X * P Z * (Y ω * L ω)) +
      (fun ω => P X * P Y * (Z ω * L ω)) -
      (fun ω => P X * P Y * P Z * L ω) := by
    funext ω
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,f,dev,P,L]
    ring
  refine ⟨hf.symm ▸ h₆.sub h₇,?_⟩
  change (∫ ω, f ω * likelihood S y ω ∂ν.toMeasure) / _ = _
  rw [hf]
  dsimp only [L]
  rw [integral_sub' h₆ h₇,integral_add' h₅ (hZ.const_mul _),
    integral_add' h₄ (hY.const_mul _),integral_add' h₃ (hX.const_mul _),
    integral_sub' h₂ (hYZ.const_mul _),integral_sub' h₁ (hXZ.const_mul _),
    integral_sub' hXYZ (hXY.const_mul _)]
  simp only [integral_const_mul,P,posterior]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
