module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Affine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! One aperture works uniformly over a disk against every observation beyond the enclosing sphere. Its insertion still lies in the enclosing interior. -/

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
open Fast (vector)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {U V : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode} {B A : VonNeumannAlgebra H}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Ω x y : H} {F : H → ℝ}
local notation "L" => generated (generators j c)
local notation "P" => planeNet G.net

open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Channel (shape compact record)
open Ward (Component Clear)
variable {D : ℝ} {r : Spacing} {z u : ℂ}

theorem distance (x : Point 2) (z u : ℂ) :
    radius (x-planeLift z) ≤ radius (x-planeLift u) + dist u z := by
  have he : planeLift (u-z) = planeLift u - planeLift z := by
    ext i
    fin_cases i <;> simp [planeLift]
  have hm : radius (planeLift u-planeLift z) = dist u z := by
    rw [← he,dist_eq_norm]
    exact (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _) (norm_nonneg _)).mp
      (Disk.plane_radius _)
  have hh := Current.Multiple.radius_triangle (x-planeLift u) (planeLift u-planeLift z)
  rw [sub_add_sub_cancel] at hh
  rw [← hm,Stress.Geometry.interaction_radius,Stress.Geometry.interaction_radius,
    Stress.Geometry.interaction_radius]
  exact hh

theorem outside (e : Bool) (ha : Trial.Away z R a)
    (hv : u ∈ ball z D) (hs : r.val + D ≤ R) :
    tsupport ⇑(shape e a.f) ⊆ Plane.remote (planeLift u) r := by
  intro x hx
  have h : R < radius (x-planeLift z) := by
    rcases Channel.side e hx with h|h
    · exact ha _ h
    have ht := ha _ h
    rwa [← Channel.plane z,← map_sub,Channel.radius_mirror] at ht
  change r.val < radius (x-planeLift u)
  linarith only [h,distance x z u,hs,mem_ball.mp hv]

theorem within (T : Component Q Δ) {R : Spacing} (hv : u ∈ ball z D) (hs : r.val + D ≤ R.val) :
    T.insertion r u ∈ Radial.interior Q (planeLift z) R := by
  apply (Plane.chamber_mem T.system ..).mpr
  have he := (Plane.chamber_mem T.system (planeLift u) r _).mp
    (Vertex.insertion_inside T.system T.joint T.vector (planeLift u) r)
  have hh : Plane.chamber (planeLift u) r ⊆ Plane.chamber (planeLift z) R := by
    intro x hx
    change radius (x-planeLift u) < r.val at hx
    change radius (x-planeLift z) < R.val
    linarith only [distance x z u,hx,hs,mem_ball.mp hv]
  exact (he.mono (Recovery.Strong.Magnetic.info_mono hh)).neg.congr (Lp.coeFn_neg _).symm

theorem aperture (T : Component Q Δ) (e : Bool) (ha : Trial.Away z R a)
    (hv : u ∈ ball z D) (hs : r.val + D ≤ R) :
    T.density c (shape e a.f) (compact e a) u = ⟪T.insertion r u,record T.system e a⟫_ℝ := by
  obtain ⟨q,hq⟩ := Ward.shape_gap e a
  rw [T.density_eq _ _ hq,Component.insertion,Component.insertion,inner_neg_left,inner_neg_left]
  exact congrArg Neg.neg (Vertex.insertion_change T.system T.joint T.eigen
    (Ward.packet_outside _ _ _ _ (hq.remote u))
    (Ward.packet_outside _ _ _ _ (outside e ha hv hs)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
