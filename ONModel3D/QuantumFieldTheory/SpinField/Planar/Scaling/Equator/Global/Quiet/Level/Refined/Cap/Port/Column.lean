module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Unique
import Mathlib.Tactic.Linarith

/-! The real radial representative of one stress component fixes both observations in every strict enclosing disk. Only the first legs must be compared with the measured row. -/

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
open Channel (shape compact record output)
open Ward (Component)
variable {D : ℝ} {r : Spacing} {z u : ℂ}

def column (T : Component Q Δ) (z : ℂ) (D : ℝ) (r R : Spacing) :=
  (Vertex.chart T.system T.joint (planeLift z) R).toContinuousLinearMap.adjoint
    (T.row z D r)

theorem coefficient (T : Component Q Δ) (d : Scalar.Law Q c Δ) (e : Bool)
    {hR : 0 < R} (ha : Far (near d z hR a)) (hs : r.val + D ≤ R) :
    ⟪column T z D r ⟨R,hR⟩,output T.system e ha⟫_ℝ =
      T.response z D c (shape e a.f) (compact e a) := by
  let R' : Spacing := ⟨R,hR⟩
  let Y := observer T.system d e ha
  rw [column,ContinuousLinearMap.adjoint_inner_left,Component.response,Component.row,
    real_inner_comm,← integral_inner (T.row_integrable z D r)]
  refine setIntegral_congr_fun measurableSet_ball fun u hu => ?_
  rw [real_inner_comm,real_inner_smul_left,aperture T e ((far d z hR).mp ha) hu hs]
  let X : Radial.interior Q (planeLift z) R' := ⟨T.insertion r u,within T (R := R') hu hs⟩
  refine congrArg (Ward.weight z D u * ·) ?_
  change ⟪X.val,Vertex.chart T.system T.joint (planeLift z) R' (output T.system e ha)⟫_ℝ =
    ⟪X.val,Y.val⟫_ℝ
  rw [Vertex.chart_inner,Radial.pairing]
  exact congrArg (inner ℝ (Radial.inward T.system (planeLift z) R' X))
    (placed_read T.system d e ha).symm

theorem compare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k) (h : Arc.Supply G j d)
    (hk : Kept G j c) (T : Component Q Δ)
    (w : ℂ) (hR : 0 < R) (hs : D < R)
    {u : Cyclic (P (ball w R)) G.vacuum} {v : Cyclic (P (ball w R)).commutant G.vacuum}
    (hF : Quest.Value u v L F y)
    (hw : ∀ a : Test Q c, Trial.Away w R a → (Echo.amplitude j G.vacuum F a).re =
      T.response w D c a.f a.support)
    (a : Test Q c) (ha : Trial.Away w R a) :
    F (vector j a) = T.diagonal w D a := by
  obtain ⟨V,hv,hm,he⟩ := chart g w hR
  let r : Spacing := ⟨R-D,sub_pos.mpr hs⟩
  have hr : r.val + D ≤ R := (sub_add_cancel _ _).le
  let Z := column T w D r ⟨R,hR⟩
  have h₁ (b : Test Q c) (hb : Far (near d w hR b)) :
      (Echo.amplitude j G.vacuum F (id b)).re = ⟪Z,output T.system false hb⟫_ℝ :=
    (hw b ((far d w hR).mp hb)).trans (coefficient T d false hb hr).symm
  have he' := (far d w hR).mpr ha
  exact (diagonal hν hS hp hQ hn hΔ g h hk hv hm hF w hR id he T.system Z h₁ a he').trans
    (congrArg (· / ‖a.wave‖^2) (coefficient T d true he' hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
