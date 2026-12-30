module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed.Codes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Record

/-! A conditional product carrying the magnetic records on its two sides. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Critical MeasureTheory Equator.Loop.Time
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Product (cut)

variable {μ : FieldLaw 2} {X Y : Set ℂ}

/-- The base, the two conditional laws and every event on the vacuum come from the
specified exterior records. The weights of the resets may vary between realizations. -/
structure Board.Recorded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {K : Set H}
    (B : Board M D K X Y) (v : H) (ι : Planar.Recovery.Plane.space μ →ₗᵢ[ℂ] H)
    (C : Collar.Codes μ X Y) : Prop where
  base : B.T.ρ = (C.chart Set.univ MeasurableSet.univ).base
  first : B.T.μ = (C.chart Set.univ MeasurableSet.univ).slot 0
  second : B.T.ν = (C.chart Set.univ MeasurableSet.univ).slot 1
  marks : ∀ s hs, Lower.Frame.Marks ι {φ | (C.c φ, C.x 0 φ, C.x 1 φ) ∈ s}
    (B.E.conjStarAlgEquiv (cut B.T.law s hs) v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
