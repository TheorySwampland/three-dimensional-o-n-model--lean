module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Functions.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation

/-! Recover the required germ symmetries from invariance of the
field law, without choosing new generating functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter MeasureTheory Critical Stress Reference
open scoped Topology

variable {Δ : ℝ}

open ProbabilityTheory
open Meet.Restart.Tagged.Omit (transform)
open Letter.Packet.Field (transform_ae)

variable {μ : FieldLaw 2} {G : Reference.Source} {f g : SpinTest 2}

private theorem invariant_germ (h : Reference.Generates G μ)
    (T : Field 2 → Field 2) (ht : MeasurePreserving T μ.toMeasure μ.toMeasure)
    (he : (fun ω : Field 2 => ω g) = (fun ω : Field 2 => ω f) ∘ T) :
    G g =ᶠ[𝓝 0] G f := by
  filter_upwards [h f,h g] with t hf hg
  have hs : AEStronglyMeasurable (fun ω : Field 2 => Real.exp (t * ω f))
      (μ.toMeasure.map T) := by
    rw [ht.map_eq]
    exact hf.1.aestronglyMeasurable
  have hx := mgf_map (X := fun ω : Field 2 => ω f) (t := t) ht.measurable.aemeasurable hs
  rw [ht.map_eq] at hx
  rw [← hf.2,← hg.2,he,hx]

theorem symmetries (h : Reference.Generates G μ) (hc : ConformalLaw μ Δ)
    (ho : Interaction.OrthogonalLaw μ) : Translation G ∧ Cubic G :=
  ⟨fun i _ => invariant_germ h (Meet.Restart.shift i) (Meet.Restart.preserving hc i) rfl,
    fun i _ => invariant_germ h (transform i) (transform_ae hc ho i) rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
