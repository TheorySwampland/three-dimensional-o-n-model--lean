module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sample.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Transfer

/-! The actual two lattice half-spaces and the limiting common record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Filter MeasureTheory
open Separation.Transfer (Square)
open scoped Topology

open Critical Scaling Strong
open QFTInfra.Foundation (Point)
open Magnetic (info)
open Exterior (Cylinder)
open StatisticalMechanics
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field.Plane
open Separation.Boundary (Markov)

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {U V : Set (Point 2)}
    {X Y : Field 2 → ℝ}

/-- Lattice spins observed at physical time zero. -/
abbrev face := CenterPlane.observed 2 (Stiffness.Markov.level 0 0)

theorem face_le : face ≤ inferInstanceAs (MeasurableSpace Ω) :=
  CenterPlane.observed_le 2 _

abbrev future := Projection.upper normal 0
abbrev past := Projection.lower normal 0

/-- Keep the two orders of observation explicit. -/
inductive Sides : Set (Point 2) → Set (Point 2) → Prop
  | forward : Sides future past
  | reverse : Sides past future

theorem Sides.swap (h : Sides U V) : Sides V U := by
  cases h
  · exact .reverse
  · exact .forward

theorem Sides.mirror (h : Sides U V) (hx : Measurable[info U] X) :
    Measurable[info V] (X ∘ zeroMirror) := by
  cases h
  · exact hx.comp zeroMirror_upper
  · exact hx.comp zeroMirror_lower

theorem Sides.markov (h : Sides U V)
    (hj : Markov μ.toMeasure (info future) (info past) zeroRecord) :
    Markov μ.toMeasure (info U) (info V) zeroRecord := by
  cases h
  · exact hj
  · refine ⟨hj.le,fun x y hx hy hX hY => transpose (hj.factor y x hy hx hY hX),?_⟩
    exact fun x hx => (hj.shared x hx).trans and_comm

theorem phase (hν : IsFreeBoundaryState betaChi ν) : Stiffness.IsPhase betaChi ν := by
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  exact Thermal.Exclusion.Detection.Positive.Transfer.phase

theorem Sides.factor (h : Sides U V) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) {b : Spacing}
    (hx : Measurable[info U] X) (hy : Measurable[info V] Y)
    (hX : MemLp (X ∘ Mesh.field S z b) 2 ν.toMeasure)
    (hY : MemLp (Y ∘ Mesh.field S z b) 2 ν.toMeasure) :
    ν.toMeasure[(X ∘ Mesh.field S z b) * (Y ∘ Mesh.field S z b) | face] =ᵐ[ν.toMeasure]
      ν.toMeasure[X ∘ Mesh.field S z b | face] * ν.toMeasure[Y ∘ Mesh.field S z b | face] := by
  cases h
  · exact transpose (Stiffness.Markov.given_mul NonGaussian.Threshold.betaChi_pos (phase hν)
      (hY.integrable one_le_two) (Sample.lower hS z b hy)
      (hX.integrable one_le_two) (Sample.upper hS z b hx) (hY.integrable_mul hX))
  · exact Stiffness.Markov.given_mul NonGaussian.Threshold.betaChi_pos (phase hν)
      (hX.integrable one_le_two) (Sample.lower hS z b hx)
      (hY.integrable one_le_two) (Sample.upper hS z b hy) (hX.integrable_mul hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end
