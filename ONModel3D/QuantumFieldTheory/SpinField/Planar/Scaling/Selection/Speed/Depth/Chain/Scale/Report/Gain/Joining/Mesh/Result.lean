module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Basic

/-! Mean-square reconstruction of arbitrary compact magnetic tests
from the single shared probe at the fine sensor scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh

open Finset MeasureTheory Critical Filter
open Critical.Interaction (Kernel)
open Recovery.Layer.Match.Pack (Probe)
open Recovery.Layer.Band.Tree (combine)
open scoped Classical Topology

variable {ψ : RealTest} {Q μ : FieldLaw 2} {K : Kernel 2}

theorem probes (hμ : Collision.HasProducts μ) (hK : RepresentsCompactMoments μ K)
    (hψ : Probe Q ψ) (h : ℝ) : Noise.Probes μ h ψ := by
  intro j f hf
  obtain ⟨M,hM⟩ := bounded hf
  obtain ⟨B,hB,hb⟩ := windows hψ hf M h
  refine ⟨fun n => sites M n f,weight h ψ f,combine M,B,hB,grows M,
    .of_forall (fun n => ⟨hb n,fun i hi => selected hi,?_⟩),?_⟩
  · simp_rw [drawn]
    have hm : Continuous (fun ω : Field 2 => ω (componentTest j (error ψ f M n))) :=
      continuous_eval_const _
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    simpa only [Fin.prod_const] using hμ 2 (fun _ => componentTest j (error ψ f M n))
  simp_rw [drawn]
  exact quadratic hK hψ j hf hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh
end
