module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law

/-! Read the translation and cubic germs of the same generating function under signed symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart

open Filter MeasureTheory Critical Stress Reference
open scoped Topology

variable {Δ : ℝ}

open ProbabilityTheory
open Meet.Restart.Tagged.Omit (transform)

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
    (ho : Spherical.SignedLaw μ) : Translation G ∧ Cubic G :=
  ⟨fun i _ => invariant_germ h (Meet.Restart.shift i) (Meet.Restart.preserving hc i) rfl,
    fun i _ => invariant_germ h (transform i) (ho.transform_ae hc i) rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart
end
