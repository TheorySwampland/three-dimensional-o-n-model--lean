module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Source.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Table

/-! The physical field admits a source before the frequency, alphabet and block channel are selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory NonGaussian Filter ProbabilityTheory
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

theorem laplace (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (f : SpinTest 2) (r t : ℝ) :
    Integrable (fun ω : Field 2 => Real.exp (t * ω f)) (Q.map (fun ω => r • ω)).toMeasure := by
  obtain ⟨c,L,_,_,hl⟩ := Meet.Restart.box_cluster hν hS hp hQ
  have hi := vector_laplace hν hS hl f (t*r/c.val)
  have hm (s : ℝ) : Continuous fun ω : Field 2 => Real.exp (s * ω f) :=
    (continuous_const.mul (continuous_eval_const _)).rexp
  rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure
    (hm _).aestronglyMeasurable (continuous_const_smul _).measurable.aemeasurable] at hi ⊢
  simpa only [Function.comp_def,smul_apply,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ c.property.ne']
    using hi

theorem generates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ G, Reference.Generates G (normalizedLaw Q) :=
  ⟨fun f => mgf (fun ω : Field 2 => ω f) (normalizedLaw Q).toMeasure,
    fun f => .of_forall fun t => ⟨laplace hν hS hp hQ f (gain Q) t,rfl⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
