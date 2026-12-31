module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Finite

/-! Transfer a sequence of approximating test probabilities from the central chart to one actual outer chart, with exactly the original approximation error. -/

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

open Carrier.Spin.Joint (FiniteReader)
open Selection.Letter.Packet.Field (origin probability)
open Recovery.Separation.Transfer (Square Vanishes)
open Recovery.Plane (Realization)
variable {Ξ Ω : Type} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {S : Set (Point 2)} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {F : ℕ → Ω → Field 2} {D : Field 2 → Field 2}

theorem law_abs (p : Law A) (x : A) : |p.mass x| ≤ 1 :=
  (abs_of_pos (p.positive x)).le.trans (p.le_one x)

structure Sequence (μ : FieldLaw 2) (U : Reader A) where
  p : ℕ → Decoder Index A
  fixed : ∀ k, Fixed (p k)
  limit : ∀ a, Tendsto (fun k => ∫ ω,
    (((p k).law (values tests ω)).mass a - (U.law ω).mass a)^2 ∂μ.toMeasure) atTop (𝓝 0)

namespace Sequence

variable (q : Sequence μ U) (d : Cell μ U S)

def read (k : ℕ) (ω : Field 2) := (q.p k).law (values d.image ω)

theorem measured (k : ℕ) (a : A) : Measurable fun ω => (q.read d k ω).mass a :=
  (q.p k).measurable a |>.comp (measurable_values _)

theorem error (k : ℕ) (a : A) :
    (∫ ω, ((q.read d k ω).mass a - (d.reader.law ω).mass a)^2 ∂μ.toMeasure) =
    ∫ ω, (((q.p k).law (values tests ω)).mass a - (U.law ω).mass a)^2 ∂μ.toMeasure := by
  let f := fun x => (((q.p k).law x).mass a - (d.decoder.law x).mass a)^2
  have hf : Measurable f := (((q.p k).measurable a).sub (d.decoder.measurable a)).pow_const _
  refine (d.test_integral f hf).trans ?_
  exact integral_congr_ae (.of_forall fun ω => by simp only [f,d.original])

theorem square (h : MeasurePreserving G ρ μ.toMeasure) (a : A) :
    Square ρ (fun k ξ => (q.read d k (G ξ)).mass a) (fun ξ => (d.reader.law (G ξ)).mass a) := by
  refine ⟨MemLp.of_bound ((d.reader.measurable a).comp h.measurable).aestronglyMeasurable 1
    (.of_forall fun _ => law_abs _ _),fun k =>
    MemLp.of_bound ((q.measured d k a).comp h.measurable).aestronglyMeasurable 1
      (.of_forall fun _ => law_abs _ _),?_⟩
  refine (q.limit a).congr fun k => ?_
  rw [← q.error d k a]
  have hm := (((q.measured d k a).sub (d.reader.measurable a)).pow_const (2:ℕ))
  have hh := integral_map h.measurable.aemeasurable
    (hm.aestronglyMeasurable (μ := ρ.map G))
  rw [h.map_eq] at hh
  exact hh

end Sequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
