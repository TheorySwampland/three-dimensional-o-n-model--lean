module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Signal

/-! Keep the real experiment, sensor preparation and verified stationary
seed together at a specified lattice scale. This is the additional data
retained when choosing the homogeneous microscopic blocks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Period.Magnetic (Trigonometric)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (of_measured)
open Selection.Letter.Packet.Sensor (step)
open Chain.Scale.Report.Gain.Ladder (tri Runs Selected)
open Chain.Scale.Report.Gain.Carrier.Common (HarmonicStart)
open UniqueCFT.Report (Law)

open Chain.Scale.Cap.Physical (Stationary stationary_packet tolerance)
open Chain.Scale.Report.Gain.Joining.Packet (Valid)
open Selection.Return.Local.Smooth (Available)
open scoped Topology
open Equator.Law (dimension)
open Selection.Letter.Period.Magnetic.Short.Free (Fields physical_fields)
open Network.Eliminate (low)
open Chain.Scale.Report.Gain.Ladder (width_tri)
open Selection.Letter.Packet.Field (Model)

open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {e : Tag.Gain} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q r n : ℕ} {f : Piece.Row q r → RealTest} {ψ : RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {ε d : ℝ}

set_option synthInstance.maxSize 1024 in
def Evidence (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (c : Spacing) (h : Tag.Fits ν ε f R e d)
    (hψ : Stair.Interior ψ) (ρ : Group3 →* Equiv.Perm A)
    (ξ θ δ τ α γ t : ℝ) (g : ↥(box n) → RealTest)
    (D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
    (η σ : ℝ) (m : ℕ) : Prop :=
  Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ α γ t g D m ∧
  Runs hν hS p Q c h hψ ξ g m ((width m:ℝ)^Δ) t D η ∧
  (∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧ ∃ a > τ,
    Chain.Scale.Report.Gain.Joining.Spherical.Cell.Recovery.{0} Q Δ
      (Chain.Scale.Report.Gain.Joining.Packet.probe Q c ψ) e ξ ζ a) ∧
  Valid.{0} Q Δ c ψ (bits ρ) (reader h ψ ξ) (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ ∧
  Selection.Letter.Packet.Field.Small (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) ∧
  ∃ (v : Model Q Δ m (A × Tag.Bits)) (s : Stationary v)
    (hv : Witness hν S p c h ψ ξ τ g t D ρ v)
    (hp₀ : 0 < entry v.system v.W 0 0) (u : Fields s.coordinates (Δ+2*σ)),
    Available s.setup ∧ Radial.Magnetic.Word.Survey.Verified v ∧ u.seed.Cubic ∧
    u.seed = Radial.Magnetic.Word.Seed.physical v hv.action hp₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
