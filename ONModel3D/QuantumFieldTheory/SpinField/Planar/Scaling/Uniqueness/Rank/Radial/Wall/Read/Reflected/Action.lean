module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Measurement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Flow

/-! Scaling the actual field reading moves every real component in its row.
The factor on the field is the factor in each transported test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace
open Stress.Shear.Net.Window (Atom reflected)

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem action_row (hs : Scales Q Δ) (s : Spacing) {R : Row} {x : Magnetic Q}
    (hx : RealizesRow R x) : RealizesRow (R.shrink Δ s) (action hs s x) := by
  have hp := Thermal.Bond.Single.preserves hs s
  refine (Lp.coeFn_compMeasurePreserving x hp).trans ?_
  refine (hp.quasiMeasurePreserving.ae_eq_comp hx).trans ?_
  refine Eventually.of_forall fun ω => ?_
  change R.apply (field Δ s ω) = (R.shrink Δ s).apply ω
  refine congrArg R.rule (funext fun i => ?_)
  change s.val ^ (Δ-3) * ω (Dilation.pull (reciprocalScale s)
    (componentTest (N := 2) (R.color i) (R.test i))) =
    ω (componentTest (N := 2) (R.color i) (placeTest Δ s 0 (R.test i)))
  rw [← smul_eq_mul,← map_smul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (Dilation.space s).surjective y
  change s.val ^ (Δ-3) • componentTest (N := 2) (R.color i) (R.test i)
    (s.val⁻¹ • s.val • z) =
    componentTest (N := 2) (R.color i) (placeTest Δ s 0 (R.test i)) (s.val • z)
  rw [inv_smul_smul₀ s.property.ne']
  change s.val ^ (Δ-3) • (R.test i z • EuclideanSpace.single (R.color i) (1:ℝ)) =
    placeTest Δ s 0 (R.test i) (s.val • z) • EuclideanSpace.single (R.color i) (1:ℝ)
  rw [placeTest_zero,smul_smul]

theorem specimen_value (hs : Scales Q Δ) (hm : Collision.HasProducts (normalizedLaw Q))
    (s : Spacing) (a : Atom) :
    RealizesRow (specimen Q Δ s a) (action hs s (pull Q (reflected hm Δ 0 quarter a))) :=
  action_row hs s (reflected_value hm a Δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
