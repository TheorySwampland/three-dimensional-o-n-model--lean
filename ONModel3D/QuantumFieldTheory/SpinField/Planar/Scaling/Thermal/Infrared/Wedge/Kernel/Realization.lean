module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection.Kernel

/-! The radial realization and the magnetic symmetry refer to the
same component normalization of the chosen heated law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {μ : Spectrum}

open NonGaussian.Pairing (WordBound)

theorem scaled_orthogonal (ho : OrthogonalLaw Q) (c : ℝ) :
    OrthogonalLaw (Q.map (fun ω => c • ω)) := by
  intro U
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  let T := fun ω : Field 2 => ω.comp R
  have hT : Measurable T := (R.precomp ℝ).continuous.measurable
  have hc : Measurable (fun ω : Field 2 => c • ω) := (continuous_const_smul c).measurable
  have he : T ∘ (fun ω => c • ω) = (fun ω => c • ω) ∘ T := by
    funext ω
    rfl
  have hu : (Q.toMeasure.map T) = Q.toMeasure := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure (ho U)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hT hc,he,← Measure.map_map hc hT,hu]

theorem realization {S : LatticeFamily} (hS : IsRawField S) (hQ : Q ∈ Reheat.family S)
    (ht : Scales Q Δ) (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (Reheat.componentKernel Q) Δ) :
    ∃ μ, ∃ r : Bond.Radial Q Δ μ, r.K = Reheat.componentKernel Q ∧
      WordBound Q ∧ OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)) := by
  obtain ⟨μ,hr,hw,_⟩ := Channel.exact_resolution hS hQ ht hl hc
  obtain ⟨_,_,_,h⟩ := hQ
  obtain ⟨M,_,hm,hk,_,_,hp⟩ := h.canonical hS ht
  have ha := Channel.axis_pair hp 1 zero_lt_one
  rw [Real.one_rpow] at ha
  let r : Bond.Radial Q Δ μ :=
    ⟨⟨Real.sqrt 2,Real.sqrt_pos.mpr (by norm_num)⟩,M,Reheat.componentKernel Q,
      hm.1,hk,hc,ha,hr,hw,hl,hu⟩
  exact ⟨μ,r,rfl,Sphere.comparison h hS,scaled_orthogonal (h.orthogonal hS) _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel
end
