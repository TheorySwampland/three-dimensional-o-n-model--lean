module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Space

/-! Inside and outside windows at the physical prediction radius.
Reflection is conjugated by a dilation so the Kelvin operation
itself still takes place at the unit sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

def interior : Set (Point 2) := {x | 0 < radius x ∧ radius x < 1/4}

def exterior : Set (Point 2) := {x | 1/4 < radius x}

def Supported (U : Set (Point 2)) (R : Row) : Prop :=
  R.compact ∧ ∀ i, tsupport ⇑(R.test i) ⊆ U

def four : Spacing := ⟨4,by norm_num⟩

def quarter : Spacing := ⟨1/4,by norm_num⟩

def mirror (Δ : ℝ) (R : Row) : Row :=
  ((R.shrink Δ four).invert Δ).shrink Δ quarter

def RealizesRow (R : Row) (x : Magnetic Q) : Prop :=
  (x : Field 2 → ℝ) =ᵐ[Q.toMeasure] R.apply

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
