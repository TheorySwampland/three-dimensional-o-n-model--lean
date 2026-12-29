module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CellDraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Integral

/-! An approximation of a joint density in first moment controls
the discrepancy in every bounded positive test after drawing one
side conditional on the finite record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory StatisticalMechanics
open Recovery.Block
open Recovery.Cell (information information_le measurable_local)

variable {α : Type} {u : Spin → α} {A D E : Set Site} {X Y : Reading}

variable [Fintype α] [mα : MeasurableSpace α] [MeasurableSingletonClass α]
    {K F : Spin × Spin → ℝ} {ε : ℝ}

open Recovery.Block.Compact (Joint)

theorem cell_error (hu : Measurable[information A] u)
    (hk : Joint vacuum (information A) (information D) K)
    (he : (∫ q, |K q - Variation.project vacuum u K q| ∂vacuum.prod vacuum) ≤ ε)
    (hf : Measurable[(information A).prod (information D)] F)
    (hv : ∀ q, F q ∈ Set.Icc (0:ℝ) 1) :
    |(∫ σ, F (σ,σ) ∂vacuum) -
      ∫ σ, Variation.project vacuum u F (σ,σ) ∂vacuum| ≤ ε := by
  have h₁ := information_le A
  have h₂ := information_le D
  have hum : Measurable u := hu.mono h₁ le_rfl
  have hfm : Measurable F := hf.mono (MeasurableSpace.prod_mono h₁ h₂) le_rfl
  have hfa (q) : |F q| ≤ 1 := (abs_of_nonneg (hv q).1).trans_le (hv q).2
  have hp : Measurable[(information A).prod (information D)] (Variation.project vacuum u F) :=
    (Variation.measurable_project vacuum h₁ hf).mono
      (MeasurableSpace.prod_mono hu.comap_le le_rfl) le_rfl
  have hq (q) : Variation.project vacuum u F q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (integral_nonneg fun _ => (hv _).1) measureReal_nonneg,
      (le_abs_self _).trans (Variation.abs_project vacuum u hfa q)⟩
  rw [hk.test F hf hv,hk.test _ hp hq,Variation.integral_project_swap hum hk.integrable hfm hfa]
  have hpk := Variation.integrable_project hum hk.integrable
  have hF : ∀ᵐ q ∂vacuum.prod vacuum, ‖F q‖ ≤ 1 :=
    .of_forall fun q => (Real.norm_eq_abs _).trans_le (hfa q)
  have hl := hk.integrable.mul_bdd hfm.aestronglyMeasurable hF
  have hr := hpk.mul_bdd hfm.aestronglyMeasurable hF
  rw [← integral_sub hl hr]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hl.sub' hr).abs
    (hk.integrable.sub' hpk).abs fun q => ?_).trans he)
  dsimp only
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hfa q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
