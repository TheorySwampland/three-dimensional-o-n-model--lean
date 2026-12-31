module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Affine

/-! Any collection of windows in a reflected half has a positive joint law after transport into the reference half-space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Letter.Packet.Field.Plane (above mirrorTest mirror_test_apply)
open Transformation.Similarity (test_compact)
open Reference.Reflection (Positive FinitePositive read form form_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)
open scoped ComplexConjugate

variable {I : Type} (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U.transpose * U = 1) (b : Point 2)

theorem shift_supported {f : SpinTest 2} (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(shiftTest U hU b f) ⊆ (fun x => U.mulVec x + b) '' tsupport ⇑f := by
  refine closure_minimal ?_
    (hf.isCompact.image ((rotationPointEquiv U hU).continuous.add continuous_const)).isClosed
  intro y hy
  obtain ⟨x,hx⟩ := (rotationPointEquiv U hU).surjective (y-b)
  change U.mulVec x = y-b at hx
  have he := eq_sub_iff_add_eq.mp hx
  refine ⟨x,subset_tsupport _ ?_,he⟩
  exact fun hz => hy (by rw [← he,shift_image,hz])

theorem reflected_law (hc : ConformalLaw Q Δ) (hp : PositiveHalf Q)
    (u v : I → SpinTest 2) (hu : ∀ i, HasCompactSupport ⇑(u i))
    (hs : ∀ i, ∀ x ∈ tsupport ⇑(u i), U.mulVec x + b ∈ above)
    (hv : ∀ i, mirrorTest (shiftTest U hU b (u i)) = shiftTest U hU b (v i)) :
    FinitePositive Q u v := by
  let j (i : I) : Upper := ⟨shiftTest U hU b (u i),
    test_compact U hU b ⟨1,one_pos⟩ 0 (hu i),
    (shift_supported U hU b (hu i)).trans (Set.image_subset_iff.mpr (hs i))⟩
  intro s F
  let Z (z : Upper → ℝ) := F (fun i : ↥s => z (j i))
  have hz : Measurable Z := F.continuous.measurable.comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hl := hp Z (MemLp.of_bound hz.aestronglyMeasurable ‖F‖
    (.of_forall fun _ => F.norm_coe_le_norm _))
  let R := fun ω : Field 2 => ω.comp (shiftTest U hU b)
  have hr := shift_preserving U hU b hc
  have he : (∫ ω, form u v s F ω ∂Q.toMeasure) =
      ∫ ω, form u v s F (R ω) ∂Q.toMeasure := by
    have ht := integral_map (μ := Q.toMeasure) hr.measurable.aemeasurable
      (form u v s F).continuous.aestronglyMeasurable
    rw [hr.map_eq] at ht
    exact ht
  rw [he]
  refine Eq.mp (congrArg (· ∈ Reference.Reflection.positive) ?_) hl
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [form_apply]
  have hm : Z (read (fun f : Upper => mirrorTest f.val) ω) =
      F (Reference.Reflection.block v s (R ω)) := by
    refine congrArg F (funext fun i => ?_)
    exact congrArg ω (hv i)
  rw [hm]
  rfl

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
