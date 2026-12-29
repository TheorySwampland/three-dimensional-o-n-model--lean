module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Hole.Reduce (view prediction_gap)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : Ξ → SpinConfiguration 2}
    (hs : MeasurePreserving s ρ ν.toMeasure)

/-- A bound for unit tests controls unnormalized magnetic cylinders. -/
theorem scaled {A B K : Set Site} {f : SpinConfiguration 2 → ℝ} {z : Lp ℝ 2 ρ}
    {C ε : ℝ} (hc : 0 < C) (hε : 0 < ε)
    (hf : Test f C) (hd : DependsOn f K) (hz : ⇑z =ᵐ[ρ] f ∘ s)
    (h : ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F K →
      (∫ σ, (ν.toMeasure[F | Cell.information A] σ -
        ν.toMeasure[F | Cell.information B] σ)^2 ∂ν.toMeasure) ≤ (ε/C)^2) :
    dist ((view hs A).starProjection z) ((view hs B).starProjection z) ≤ ε := by
  let g := fun σ => C⁻¹ * f σ
  have hg : Test g 1 := by
    refine ⟨measurable_const.mul hf.1,fun σ => ?_⟩
    rw [show g σ = C⁻¹ * f σ from rfl,abs_mul,abs_of_pos (inv_pos.mpr hc)]
    exact (mul_le_mul_of_nonneg_left (hf.2 σ) (inv_pos.mpr hc).le).trans_eq
      (inv_mul_cancel₀ hc.ne')
  have hg' : MemLp g 2 ν.toMeasure := MemLp.of_bound hg.1.aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hg.2 σ))
  have hz' : ⇑(C⁻¹ • z) =ᵐ[ρ] g ∘ s :=
    (Lp.coeFn_smul _ _).trans (hz.mono fun _ hi => congrArg (C⁻¹ * ·) hi)
  have hgap := h g hg (fun _ _ hi => congrArg (C⁻¹ * ·) (hd hi))
  rw [← prediction_gap hs hg' hz',map_smul,map_smul,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),← dist_eq_norm] at hgap
  have hbound := (sq_le_sq₀ (mul_nonneg (inv_pos.mpr hc).le dist_nonneg)
    (div_pos hε hc).le).mp hgap
  rw [div_eq_inv_mul] at hbound
  exact le_of_mul_le_mul_left hbound (inv_pos.mpr hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior
end
