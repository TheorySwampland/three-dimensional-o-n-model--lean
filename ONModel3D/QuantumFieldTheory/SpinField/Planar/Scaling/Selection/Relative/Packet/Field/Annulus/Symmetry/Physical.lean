module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Rotation.Scalar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Low energies of the physical finite group at a measured
cluster are primary and fixed by continuous coordinate rotations.
The internal symmetry used to discard lowerings is the half-turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

open NonGaussian (betaChi)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth)
open Physical (primary primary_finite quarter_fixed sample)

theorem scalar {x : space Q Δ} (s : Field.Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (hp : p ≤ 3)
    (hx : x ∈ fixed s ho) (h : x ∈ Primary (magneticExtension (normalizedKernel Q)) Δ p)
    (hij : i < j) (θ : ℝ) : turn (magneticExtension (normalizedKernel Q)) Δ i j θ x = x := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have hA := angular_positive hc hb p
  have := primary_finite s p
  let y : Primary (magneticExtension (normalizedKernel Q)) Δ p := ⟨x,h⟩
  rw [← neg_neg θ]
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · exact congrArg Subtype.val (Physical.Rotation.scalar hA hp (turnX hc hb p) y
      (Subtype.ext (quarter_fixed s ho (by decide : (0:Fin 3) ≠ 1) hx)) (-θ))
  · exact congrArg Subtype.val (Physical.Rotation.scalarY hA hp (turnY hc hb p) y
      (Subtype.ext (quarter_fixed s ho (by decide : (0:Fin 3) ≠ 2) hx)) (-θ))
  exact congrArg Subtype.val (Physical.Rotation.scalarZ hA hp (turnZ hc hb p) y
    (Subtype.ext (quarter_fixed s ho (by decide : (1:Fin 3) ≠ 2) hx)) (-θ))

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (s : Field.Radial.System Q (dimension f Q))
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q))

include hν hS hf hw hQ

theorem physical (hp : p ≤ 3) :
    fixedEigen s ho p ≤ Primary (magneticExtension (normalizedKernel Q)) (dimension f Q) p := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hl := (hg.calibrated hν hS hf hQ (hw.primary hν hS hf hQ).2.1).1
  obtain ⟨h⟩ := sample hν hS hf hQ s
  exact primary s ho h (by linarith only [hl,hg.gap]) hp

theorem physical_turn (hp : p ≤ 3) {x : space Q (dimension f Q)}
    (hx : x ∈ fixedEigen s ho p) (hij : i < j) (θ : ℝ) :
    turn (magneticExtension (normalizedKernel Q)) (dimension f Q) i j θ x = x :=
  scalar s ho hp hx.2 (physical hν hS hf hw hQ s ho hp hx) hij θ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
