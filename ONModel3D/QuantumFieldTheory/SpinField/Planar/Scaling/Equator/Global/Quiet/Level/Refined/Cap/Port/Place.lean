module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Chart

/-! The affine unit change of the radial column agrees with the physical normalization of every exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

open NonGaussian (betaChi)
open Scalar (generators generated Placement Acts)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate conjugate_mul)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric
open Pose (near)
open Channel (turn)
open Fast (vector)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {U V : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode} {B A : VonNeumannAlgebra H}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Ω x y : H} {F : H → ℝ}
local notation "L" => generated (generators j c)
local notation "P" => planeNet G.net

open Selection.Letter.Packet.Field
open Plane.Vertex (unit place affine)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply)
open Thermal.Bond.Single (reciprocalScale)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Channel (shape compact record output)
variable (s : Radial.System Q Δ)

theorem recenter (d : Scalar.Law Q c Δ) (e : Bool) (w : ℂ) (hR : 0 < R) (a : Test Q c) :
    shape e (near d w hR a).f = Disk.centreTest Δ w hR (shape e a.f) := by
  rw [coordinates,Channel.tilt_plane]

theorem centre_near (d : Scalar.Law Q c Δ) (w : ℂ) (hR : 0 < R) (a : Test Q c) :
    near d w hR (a.circle d w hR) = radial d (near d w hR a) := by
  refine Test.ext ?_
  have he := Disk.centreTest_circle Δ w hR a.f
  rw [← coordinates d w hR a] at he
  exact (coordinates d w hR (a.circle d w hR)).trans
    (he.trans (Channel.radial_shape d false (near d w hR a)))

theorem near_norm (d : Scalar.Law Q c Δ) (w : ℂ) (hR : 0 < R) (a : Test Q c) :
    ‖(near d w hR a).wave‖ = ‖a.wave‖ := by
  rw [near,Test.resize_wave,Test.offset_wave,LinearIsometry.norm_map,LinearIsometry.norm_map]

theorem affine_value (d : Scalar.Law Q c Δ) (e : Bool) (w : ℂ) (hR : 0 < R)
    (a : Test Q c) (ω : Field 2) :
    Level.value (c / gain Q) (shape e (near d w hR a).f)
      (affine Δ (planeLift w) ⟨R,hR⟩ ω) = Level.value (c / gain Q) (shape e a.f) ω := by
  rw [recenter]
  let f := shape e a.f
  let g := Disk.centreTest Δ w hR f
  change (c / gain Q) * (R ^ (Δ-3) * ω (SchwartzMap.compSubConstCLM ℝ (planeLift w)
    (Dilation.pull (reciprocalScale ⟨R,hR⟩) (componentTest (N := 2) 0 g)))) =
    (c / gain Q) * ω (componentTest 0 f)
  rw [← smul_eq_mul (R^(Δ-3)),← map_smul]
  refine congrArg (fun t => c / gain Q * ω t) (SchwartzMap.ext fun y => ?_)
  change R^(Δ-3) • (Disk.centreTest Δ w hR f (R⁻¹ • (y-planeLift w)) •
    EuclideanSpace.single (0 : Fin 2) (1:ℝ)) = f y • EuclideanSpace.single 0 (1:ℝ)
  rw [Disk.centreTest_apply,smul_inv_smul₀ hR.ne',sub_add_cancel,smul_smul,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hR _).ne']

theorem place_record (d : Scalar.Law Q c Δ) (e : Bool) (w : ℂ) (hR : 0 < R)
    (a : Test Q c) :
    place s (planeLift w) ⟨R,hR⟩ (record s e (near d w hR a)) = record s e a := by
  have hp := Plane.Vertex.preserving s (planeLift w) ⟨R,hR⟩
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hp).trans ?_
  refine (hp.quasiMeasurePreserving.ae_eq_comp (Ward.packet_ae s c _ (compact e (near d w hR a)))).trans ?_
  refine EventuallyEq.trans (.of_forall fun ω => ?_) (Ward.packet_ae s c _ (compact e a)).symm
  exact congrArg exp (affine_value d e w hR a ω)

def observer (d : Scalar.Law Q c Δ) (e : Bool) {w : ℂ} {hR : 0 < R}
    (ha : Far (near d w hR a)) : Radial.exterior s (planeLift w) ⟨R,hR⟩ :=
  ⟨record s e a,by
    rw [← place_record s d e w hR a]
    exact Plane.Vertex.remote_place s _ _ (Channel.exterior s e ha).property⟩

theorem placed_read (d : Scalar.Law Q c Δ) (e : Bool) {w : ℂ} {hR : 0 < R}
    (ha : Far (near d w hR a)) :
    Radial.outward s (planeLift w) ⟨R,hR⟩ (observer s d e ha) = output s e ha := by
  have he := Plane.Vertex.outward_place s (planeLift w) ⟨R,hR⟩ (Channel.exterior s e ha)
  refine Eq.trans ?_ he
  exact congrArg (Radial.outward s (planeLift w) ⟨R,hR⟩)
    (Subtype.ext (place_record s d e w hR a).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
