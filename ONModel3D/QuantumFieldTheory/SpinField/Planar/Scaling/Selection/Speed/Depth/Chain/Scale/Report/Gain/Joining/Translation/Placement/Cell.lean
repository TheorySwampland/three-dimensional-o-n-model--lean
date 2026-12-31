module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Factor

/-! A placed reader has exactly the same private probabilities in distribution as its untransformed version, with measurable dependence on the image region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {S : Set (Point 2)}

structure Cell (μ : FieldLaw 2) (U : Reader A) (S : Set (Point 2)) where
  decoder : Decoder Index A
  original : ∀ ω, decoder.law (values tests ω) = U.law ω
  image : Index → SpinTest 2
  same : μ.toMeasure.map (values tests) = μ.toMeasure.map (values image)
  support : ∀ i, tsupport ⇑(image i) ⊆ S

namespace Cell

variable (d : Cell μ U S)

def reader := evaluation d.decoder d.image

theorem local_read (a : A) : Measurable[information S] (fun ω => (d.reader.law ω).mass a) := by
  let : MeasurableSpace (Field 2) := information S
  have hm : Measurable (values d.image) := Measurable.of_eval fun i => supported (d.support i)
  exact (d.decoder.measurable a).comp hm

theorem same_law :
    μ.toMeasure.map (fun ω => (d.reader.law ω).mass) =
      μ.toMeasure.map (fun ω => (U.law ω).mass) := by
  let f := fun x => (d.decoder.law x).mass
  have hm : Measurable f := Measurable.of_eval d.decoder.measurable
  have he : (fun ω => (U.law ω).mass) = f ∘ values tests :=
    funext fun ω => congrArg Law.mass (d.original ω).symm
  change μ.toMeasure.map (f ∘ values d.image) = _
  rw [he,← Measure.map_map hm (measurable_values _),← d.same,
    Measure.map_map hm (measurable_values _)]

theorem test_integral (f : (Index → ℝ) → ℝ) (hf : Measurable f) :
    (∫ ω, f (values d.image ω) ∂μ.toMeasure) = ∫ ω, f (values tests ω) ∂μ.toMeasure := by
  rw [← integral_map (measurable_values d.image).aemeasurable hf.aestronglyMeasurable,
    ← d.same,integral_map (measurable_values tests).aemeasurable hf.aestronglyMeasurable]

end Cell

theorem tests_supported (i : Index) : tsupport ⇑(tests i) ⊆ core (1/2) := by
  refine closure_minimal (fun x hx => Classical.byContradiction fun h => hx (i.property.2 x h)) ?_
  exact isClosed_le continuous_norm continuous_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
