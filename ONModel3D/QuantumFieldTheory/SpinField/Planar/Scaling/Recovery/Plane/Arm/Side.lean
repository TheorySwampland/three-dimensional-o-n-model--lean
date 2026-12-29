module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Record

/-! Exterior records and the single-side representatives used on a common lattice refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm

open Critical Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Plane.Contact (planePosition sampledInformation)
open Hole (Reading)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Conditional projections on the true exterior converge to the
magnetic record on its open interior. -/
abbrev Regular (ρ : Measure Ξ) (ν : ProbabilityMeasure Config) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (G : Ξ → Field 2) (a : ℕ → Spacing) (Y : Set ℂ) :=
  Transports ρ ν.toMeasure μ π G (fun i => sampledInformation (a i) Yᶜ)
    (Footprint.J μ (closure Y)ᶜ)

/-- All real contractions whose true-angle readings avoid the open
hole and have a magnetic mean-square limit. -/
def side (ρ : Measure Ξ) (π : ℕ → Ξ → Config) (G : Ξ → Field 2)
    (a : ℕ → Spacing) (U : Ultrafilter ℕ) (Y : Set ℂ) : Set (ℕ → Reading) :=
  {b | (∀ᶠ i in U, ∀ k ∈ (b i).s, planePosition (a i) k.1 ∉ Y) ∧
    ∃ f : Field 2 → ℝ, Measurable[zeroRecord] f ∧ (∀ φ, |f φ| ≤ 1) ∧
      Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - f (G ξ))^2 ∂ρ) U (𝓝 0)}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm
end
