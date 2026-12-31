module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Diagonal

/-! For a fixed pair of depths the discrepancy itself is a bounded continuous magnetic test. -/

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

variable {q : Sequence μ U} {d : Cell μ U S}
    {L : ℕ → Ω → Law A} {k : ℕ → ℕ} {ε : ℕ → ℝ}

open scoped BoundedContinuousFunction

theorem Fixed.continuous {p : Decoder I A} (h : Fixed p) (g : I → SpinTest 2) (x : A) :
    Continuous fun ω => (p.law (values g ω)).mass x := by
  obtain ⟨J,t,u,f,hf,hp⟩ := h
  simp only [hp]
  exact (hf x).comp (continuous_pi fun j => continuous_eval_const (g (u j)))

namespace Sequence

variable (q d)

def test (x : A) (k j : ℕ) : Field 2 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => |(q.read d k ω).mass x - (q.read d j ω).mass x|)
    (((q.fixed k).continuous d.image x).sub ((q.fixed j).continuous d.image x)).abs
    (1+1) fun ω => by
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub ..).trans (add_le_add (law_abs _ _) (law_abs _ _))

def shifted (h : Continuous D) (x : A) (k j : ℕ) : Field 2 →ᵇ ℝ :=
  (q.test d x k j).compContinuous ⟨D,h⟩

theorem shifted_integral (h : Continuous D) (hd : MeasurePreserving D μ.toMeasure μ.toMeasure)
    (x : A) (k j : ℕ) :
    (∫ ω, q.shifted d h x k j ω ∂μ.toMeasure) = q.pair d x k j := by
  have hh := integral_map hd.measurable.aemeasurable
    ((q.test d x k j).continuous.measurable.aestronglyMeasurable (μ := μ.toMeasure.map D))
  rw [hd.map_eq] at hh
  exact hh.symm

end Sequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
