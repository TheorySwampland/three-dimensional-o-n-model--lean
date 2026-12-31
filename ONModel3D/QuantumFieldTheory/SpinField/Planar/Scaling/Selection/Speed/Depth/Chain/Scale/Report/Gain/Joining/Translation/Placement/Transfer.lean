module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Strong

/-! A single lattice restart estimate, measured before the coupling, suffices for convergence on every magnetic realization. -/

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

variable {L : ℕ → Ω → Law A} {q : Sequence μ U} {d : Cell μ U S}

def Restarts (ν : Measure Ω) (F : ℕ → Ω → Field 2) (D : Field 2 → Field 2)
    (q : Sequence μ U) (d : Cell μ U S) (L : ℕ → Ω → Law A) : Prop :=
  ∀ x : A, ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ k, ∀ᶠ n in atTop,
    (∫ σ, |(L n σ).mass x - (q.read d k (D (F n σ))).mass x| ∂ν) ≤ r k

omit [IsProbabilityMeasure ν] in
theorem Restarts.vanishes (h : Restarts ν F D q d L)
    (r : Realization ρ ν μ π G F) (hd : MeasurePreserving D μ.toMeasure μ.toMeasure)
    (ht : Pulls D) (hl : ∀ i x, Measurable fun σ => (L i σ).mass x) (x : A) :
    Vanishes ρ (fun i ξ => (L i (π i ξ)).mass x - (d.reader.law (D (G ξ))).mass x) := by
  obtain ⟨e,he,hk⟩ := h x
  have hu := q.square d (hd.comp r.field) x
  have hv := fun k => (q.fixed k).square d.image r hd.measurable ht x
  refine Square.vanishes (P := fun i ξ => (L i (π i ξ)).mass x)
    (p := fun ξ => (d.reader.law (D (G ξ))).mass x) ?_
  refine Carrier.Spin.Joint.square_of_restarts
    (fun i => (hl i x).comp (r.mesh i).measurable) (fun _ _ => law_abs _ _)
    (fun _ _ _ => law_abs _ _) hv hu he ?_
  intro k
  filter_upwards [hk k] with i hi
  have hh := integral_map (r.mesh i).measurable.aemeasurable
    (((hl i x).sub ((q.measured d k x).comp (hd.measurable.comp (r.measurable i)))).abs.aestronglyMeasurable
      (μ := ρ.map (π i)))
  rw [(r.mesh i).map_eq] at hh
  exact hh.symm.le.trans hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
