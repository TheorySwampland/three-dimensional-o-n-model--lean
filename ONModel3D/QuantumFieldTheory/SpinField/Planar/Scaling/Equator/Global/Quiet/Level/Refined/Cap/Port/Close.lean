module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reciprocal.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Balance

/-! A single magnetic component on the exterior of a normalized disk determines the charge in both orientations of a compact spherical test. -/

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

open Loop.Ratio (radius)
open Cap.Window (innerForm outerForm)
open Refined.Dyadic (step)
variable {p₀ : ℂ} {z : ℝ × ℝ} {b₀ i o δ T t ρ : ℝ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
local notation "M" => Table.net G z
local notation "s₀" => Level.orbit z
local notation "w₀" => Level.orbit z • p₀
local notation "R₀" => Level.orbit z * b₀
local notation "F₀" => innerForm M G.vacuum (radius z) (step t) p₀ b₀ i o
local notation "S₀" => outerForm M G.vacuum (radius z) (step t) p₀ b₀ i o
variable [TopologicalSpace.SeparableSpace H] [(generated (generators j c)).HasOrthogonalProjection]

theorem close (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j d hΔ hT x z t)
    (hP : Pair M (radius z) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius z) t (ball p₀ b₀))
    (hρ : ρ ∈ Icc (2/5:ℝ) (11/5)) (hb : Polar.Placed z p₀ b₀ ρ)
    (hR : 0 < R₀)
    (hx : ∀ a : Test Q c, S₀ (vector j (a.circle d w₀ hR)) = F₀ (vector j a))
    (A : Ward.Component Q Δ) (hw : ∀ a : Test Q c, Trial.Away w₀ (s₀*(o+1)) a →
      (Echo.amplitude j G.vacuum F₀ a).re = A.response 0 1 c
        (near d w₀ hR a).f (near d w₀ hR a).support) :
    Trial.Compared G j d hΔ hT z t p₀ b₀ ρ i o := by
  obtain ⟨_,_,g,_⟩ := r.record.sample.frame
  have hf := A.regular hν hS hp hQ hn hΔ g w₀ R₀
  have he := interpret hν hS hp hQ hn r hP ha A hf fun a he =>
    (hw a he).trans (Reciprocal.response A d false w₀ hR a).symm
  have hh := A.balanced d hT r.record.sample.patch hρ hb
  exact ⟨_,hf,Reciprocal.balance_on_cut r hP hR A hx he hh,0,0,fun a _ => he a⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
