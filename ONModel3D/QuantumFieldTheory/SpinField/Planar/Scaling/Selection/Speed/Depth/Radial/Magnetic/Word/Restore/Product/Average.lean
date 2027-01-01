module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Bound
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Project an exterior multiplier onto the conditioning band and keep a further bounded factor on the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Filter Finset MeasureTheory
open scoped Classical

variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y Z W : Ω → ℝ} {a b : ℝ}

omit [IsFiniteMeasure μ] in
theorem Capped.conditional (hX : Capped μ X) (hm : m ≤ mΩ) :
    Capped μ (μ[X | m]) := by
  obtain ⟨_,C,hC⟩ := hX
  refine ⟨stronglyMeasurable_condExp.measurable.mono hm le_rfl,C,?_⟩
  simp only [← Real.norm_eq_abs] at hC ⊢
  exact ae_bdd_norm_condExp_of_ae_bdd_norm hC

theorem project (hm : m ≤ mΩ) (hX : Capped μ X) (hW : Capped μ W)
    (hw : Measurable[m] W) :
    (∫ ω, W ω * μ[X | m] ω ∂μ) = ∫ ω, W ω * X ω ∂μ := by
  have he := condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable
    (hW.mul hX).integrable hX.integrable
  exact (integral_congr_ae he.symm).trans (integral_condExp hm)

theorem project_pair (hm : m ≤ mΩ) (hX : Capped μ X) (hW : Capped μ W)
    (hY : Capped μ Y) (hy : Measurable[m] Y)
    (hs : μ[X * W | m] =ᵐ[μ] μ[X | m] * μ[W | m]) :
    (∫ ω, W ω * Y ω * X ω ∂μ) =
      ∫ ω, μ[W | m] ω * Y ω * μ[X | m] ω ∂μ := by
  have ha := project hm (hX.mul hW) hY hy
  rw [integral_congr_ae (show (fun ω => Y ω * μ[X * W | m] ω) =ᵐ[μ]
      (fun ω => Y ω * (μ[X | m] ω * μ[W | m] ω)) from
        hs.mono fun ω hi => congrArg (Y ω * ·) hi)] at ha
  refine (integral_congr_ae ?_).trans (ha.symm.trans (integral_congr_ae ?_))
  · exact .of_forall fun _ => by simp only [Pi.mul_apply]; ac_rfl
  exact .of_forall fun _ => by ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
