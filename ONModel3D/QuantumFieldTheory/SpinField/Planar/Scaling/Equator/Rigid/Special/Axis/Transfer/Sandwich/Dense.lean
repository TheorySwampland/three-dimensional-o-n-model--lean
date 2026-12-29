module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Bounded complex readings of the zero record are dense in the plane Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical MeasureTheory Set
open Recovery.Plane (space)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)

theorem bounded_plane_dense (μ : FieldLaw 2) :
    Dense {x : space μ | ∃ C ≥ (0 : ℝ), ∀ᵐ ω ∂μ.toMeasure, ‖x.val ω‖ ≤ C} := by
  let ambient : MeasurableSpace (Field 2) := inferInstance
  let ν : @Measure (Field 2) ambient := μ.toMeasure
  let ρ := ν.trim zeroRecord_le
  let V : space μ ≃ₗᵢ[ℂ] Lp ℂ 2 ρ := lpMeasToLpTrimLie ℂ ℂ 2 μ.toMeasure zeroRecord_le
  let _ : MeasurableSpace (Field 2) := zeroRecord
  have hd : Dense (Lp.simpleFunc ℂ 2 ρ : Set (Lp ℂ 2 ρ)) :=
    Lp.simpleFunc.dense (p := (2 : ENNReal)) ENNReal.ofNat_ne_top
  refine (V.symm.surjective.denseRange.dense_image V.symm.continuous hd).mono ?_
  rintro _ ⟨f,hf,rfl⟩
  let F : Lp.simpleFunc ℂ 2 ρ := ⟨f,hf⟩
  let g := Lp.simpleFunc.toSimpleFunc F
  have h₁ : ⇑(V.symm f).val =ᵐ[ν] ⇑f := lpTrimToLpMeas_ae_eq zeroRecord_le f
  have h₂ : ⇑g =ᵐ[ν] ⇑f := ae_eq_of_ae_eq_trim (Lp.simpleFunc.toSimpleFunc_eq_toFun F)
  obtain ⟨C,hC⟩ := ((g.finite_range).image (norm : ℂ → ℝ)).bddAbove
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  filter_upwards [h₁,h₂] with ω h₁' h₂'
  rw [h₁', ← h₂']
  exact (hC ⟨g ω, mem_range_self ω, rfl⟩).trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
