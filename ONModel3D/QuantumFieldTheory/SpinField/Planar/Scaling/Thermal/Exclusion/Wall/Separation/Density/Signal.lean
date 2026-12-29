module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.RedrawIntegral

/-! An upper angular reading is itself a vector of vacuum norm at
most one. It may see the entire upper half space. Only the lower
insertion needs to be projected onto the separating plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics
open scoped Topology InnerProductSpace
open Detection.Positive.Transfer (plane)
open Detection.Positive.Cross (Space)
open Stiffness.Markov (upper lower)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {W Z : Reading} {X Y : Space}

theorem angular (hW : TestBound W 1) :
    ∃ Y : Space, ‖Y‖ ≤ 1 ∧ ⇑Y =ᵐ[vacuum] W := by
  have hm : MemLp W 2 vacuum :=
    .of_bound hW.1.aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hW.2 σ))
  let Y : Space := hm.toLp _
  have he : ⇑Y =ᵐ[vacuum] W := hm.coeFn_toLp
  refine ⟨Y,?_,he⟩
  have hb : ∀ᵐ σ ∂vacuum, ‖Y σ‖ ≤ 1 := he.mono fun σ h =>
    by rw [h,Real.norm_eq_abs]; exact hW.2 σ
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one hb

theorem angular_pair (hW : TestBound W 1) (hw : DependsOn W (upper 2 0))
    (hZ : Measurable Z) (hi : Integrable Z vacuum) (hz : DependsOn Z (lower 2 0))
    (hY : ⇑Y =ᵐ[vacuum] W) (hX : ⇑X =ᵐ[vacuum] predictOld (plane 0) Z) :
    (∫ σ, Z σ * W σ ∂vacuum) = ⟪Y,X⟫_ℝ := by
  have hj : Integrable (W * Z) vacuum := by
    rw [mul_comm]
    exact hi.mul_bdd hW.1.aestronglyMeasurable (c := 1)
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hW.2 σ))
  simp_rw [mul_comm (Z _)]
  rw [(reset_upper 2 0).pair (fun _ h => le_antisymm h.1 h.2) hW.1 hZ hw hz hj,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hY,hX] with σ h₁ h₂
  rw [Real.inner_apply,h₁,h₂]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
