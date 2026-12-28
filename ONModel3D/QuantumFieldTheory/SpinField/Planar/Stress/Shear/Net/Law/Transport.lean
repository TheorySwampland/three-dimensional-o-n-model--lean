module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Plan

/-! Transfer an identity on a single measured table to the centred
plan. Simultaneous motions may act on both the public design and the
hidden field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

variable {I A : Type} [Fintype I] [MeasurableSpace A]
    {μ : FieldLaw 2} {D : A → Table I} {x : Point 2} {r c B M L L' : ℝ}
    {w v : A → Weight I} {P : Measure A} [IsProbabilityMeasure P]
    {θ : Field 2 ≃ᵐ Field 2} {τ : A ≃ᵐ A} {Z Y : Space μ} {d : ℝ}

theorem transformed_pair (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    {U V : Field 2 → ℝ} (hu : ∀ ω, U (θ ω) = d * V ω)
    (hz : ∀ᵐ ω ∂μ.toMeasure, Z (θ ω) = Y ω) :
    (∫ ω, (U ω - ∫ η, U η ∂μ.toMeasure) * Z ω ∂μ.toMeasure) =
      d * (∫ ω, (V ω - ∫ η, V η ∂μ.toMeasure) * Y ω ∂μ.toMeasure) := by
  rw [← hθ.integral_comp' (fun ω => (U ω - ∫ η, U η ∂μ.toMeasure) * Z ω),
    ← hθ.integral_comp' U, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hz] with ω hω
  simp only [hu,hω,integral_const_mul]
  rw [← mul_sub,mul_assoc]

theorem ValidPlan.transform (h : ValidPlan μ D x r c B M L w)
    (h' : ValidPlan μ D x r c B M L' v) (hm : RegularLaw μ)
    (hτ : MeasurePreserving τ P P) (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    (ht : ∀ᵐ a ∂P, ∀ ω, (D a).rootRead μ M (w a) (θ ω) =
      d * (D (τ a)).rootRead μ M (v (τ a)) ω)
    (hz : ∀ᵐ ω ∂μ.toMeasure, Z (θ ω) = Y ω) (t : ℝ) :
    ⟪plan μ P D M t w,Z⟫_ℝ = d * ⟪plan μ P D M t v,Y⟫_ℝ := by
  rw [h.pair hm,h'.pair hm,mul_left_comm d t,← integral_const_mul d]
  refine congrArg (t * ·) ?_
  rw [← hτ.integral_comp' (fun a => d * ∫ ω, ((D a).rootRead μ M (v a) ω -
    ∫ η, (D a).rootRead μ M (v a) η ∂μ.toMeasure) * Y ω ∂μ.toMeasure)]
  refine integral_congr_ae ?_
  filter_upwards [ht] with a ha
  exact transformed_pair hθ ha hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
