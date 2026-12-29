module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Code.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Definition
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Conditional coordinates whose slots are codes of the exterior field records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory ProbabilityTheory
open Critical
open Recovery.Plane (space)
open Recovery.Plane.Footprint (J)
open Recovery.Plane.Arm.Product (Chart Code)
open Recovery.Plane.Arm.Record (Generates)

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : FieldLaw 2}

/-- The vector is the embedded indicator of a field event. -/
def Marks (j : space μ →ₗᵢ[ℂ] H) (S : Set (Field 2)) (v : H) : Prop :=
  ∃ y : space μ, ⇑y.val =ᵐ[μ.toMeasure] S.indicator (fun _ => (1:ℂ)) ∧ j y = v

/-- The union of the holes other than the chosen one. -/
def others (h : ι → Set ℂ) (i : ι) : Set ℂ := ⋃ k, ⋃ _ : k ≠ i, h k

/-- The magnetic record on the exterior of an open set. -/
@[instance_reducible] def outside (μ : FieldLaw 2) (Y : Set ℂ) : MeasurableSpace (Field 2) :=
  J μ (closure Y)ᶜ

variable [Fintype ι] [CompleteSpace H]

/-- Coordinates presented by the magnetic records outside all holes and outside
all holes but one. The restrictions to one-sided events act on the vacuum as
the corresponding field indicators. -/
structure Record {Ω : H} {j : space μ →ₗᵢ[ℂ] H} (h : ι → Set ℂ) {q : Chart ι Code Code}
    (e : Recovery.Plane.Arm.Product.Coordinates q Ω j) where
  c : Field 2 → Code
  x : ι → Field 2 → Code
  measurable_c : Measurable[outside μ (⋃ k, h k)] c
  measurable_x : ∀ i, Measurable[outside μ (others h i)] (x i)
  generates_c : Generates μ.toMeasure (outside μ (⋃ k, h k)) c
  generates_x : ∀ i, Generates μ.toMeasure (outside μ (others h i)) (x i)
  base : q.base = μ.toMeasure.map c
  joint : ∀ i, q.base.compProd (q.slot i) = μ.toMeasure.map (fun φ => (c φ,x i φ))
  marks : ∀ i s hs, Marks j {φ | (c φ,x i φ) ∈ s} (e.U.conjStarAlgEquiv (q.side i s hs) Ω)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
