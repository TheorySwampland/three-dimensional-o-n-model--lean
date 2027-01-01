module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Bounded
import Mathlib.Tactic.Linarith

/-! It suffices to test a proposed predictor against one exterior variable and every bounded function of the report. The exterior variable's own posterior supplies the final test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open MeasureTheory Filter
open Product (Capped)
open Stress.Fixed.Gap.Report (Test)
open scoped Classical

variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X W : Ω → ℝ} {δ B : ℝ} {y : Ω → Y}

abbrev keys (y : Ω → Y) := MeasurableSpace.comap y ⊤

def Controlled (μ : Measure Ω) (y : Ω → Y) (X W : Ω → ℝ) (δ : ℝ) :=
  ∃ r : Y → ℝ, UnitTest r ∧
    |(∫ ω, W ω * X ω ∂μ) - ∫ ω, W ω * r (y ω) ∂μ| ≤ δ ∧
    ∀ h : Y → ℝ, UnitTest h →
      |(∫ ω, X ω * h (y ω) ∂μ) - ∫ ω, r (y ω) * h (y ω) ∂μ| ≤ δ

omit [IsFiniteMeasure μ] in
theorem Limited.capped (h : Limited μ X) : Capped μ X := ⟨h.meas,1,h.bound⟩

theorem posterior (hy : keys y ≤ mΩ) (hX : Limited μ X) (hW : Limited μ W)
    (hc : Controlled μ y X W δ) :
    |(∫ ω, μ[X | keys y] ω * W ω ∂μ) - ∫ ω, X ω * W ω ∂μ| ≤ 2*δ := by
  let _ : MeasurableSpace Y := ⊤
  obtain ⟨r,hr,hr',hh⟩ := hc
  have hw : ∀ᵐ ω ∂μ, |μ[W | keys y] ω| ≤ 1 :=
    ae_bdd_abs_condExp_of_ae_bdd_abs hW.bound
  obtain ⟨h,hb,hv⟩ := Ring.remote_test (z := y) zero_le_one
    stronglyMeasurable_condExp.measurable hw
  simp only [mul_one] at hv
  have h' := hh h hb.2
  have h₁ : (∫ ω, μ[X | keys y] ω * W ω ∂μ) = ∫ ω, X ω * h (y ω) ∂μ := by
    rw [← Product.project hy hW.capped (hX.capped.conditional hy)
      stronglyMeasurable_condExp.measurable]
    have hj := Product.project hy hX.capped (hW.capped.conditional hy)
      stronglyMeasurable_condExp.measurable
    simp_rw [mul_comm (μ[W | keys y] _) _] at hj
    rw [hj]
    exact integral_congr_ae (hv.mono fun _ he => congrArg (_ * ·) he)
  have hm : Measurable[keys y] (fun ω => r (y ω)) :=
    (show Measurable r from fun _ _ => trivial).comp (comap_measurable y)
  have hm' : Capped μ (fun ω => r (y ω)) :=
    ⟨hm.mono hy le_rfl,1,.of_forall fun _ => hr _⟩
  have h₂ : (∫ ω, r (y ω) * h (y ω) ∂μ) = ∫ ω, W ω * r (y ω) ∂μ := by
    simp_rw [mul_comm (W _) _]
    rw [← Product.project hy hW.capped hm' hm]
    exact integral_congr_ae (hv.mono fun _ he => congrArg (_ * ·) he.symm)
  rw [h₁,two_mul]
  rw [h₂] at h'
  simp_rw [mul_comm (W _) (X _)] at hr'
  rw [abs_sub_comm] at hr'
  exact (abs_sub_le _ _ _).trans (add_le_add h' hr')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
