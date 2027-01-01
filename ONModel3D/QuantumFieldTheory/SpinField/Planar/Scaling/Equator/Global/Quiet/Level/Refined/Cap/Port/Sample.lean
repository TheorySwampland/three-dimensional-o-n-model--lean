module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Threshold

/-! Each admissible pair has a genuine radial readout in the enclosing sphere fixed by its outer cut. A projected equality at this one radius gives the whole physical charge. -/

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
open Selection.Letter.Packet.Field
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
variable [TopologicalSpace.SeparableSpace H] [(generated (generators j c)).HasOrthogonalProjection]
    (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j d hΔ hT x z t)
    (hP : Pair (Table.net G z) (radius z) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius z) t (ball p₀ b₀))
local notation "h₀" => mul_pos r.record.sample.state.scale hP.target.positive
local notation "W₀" => Echo.amplitude j G.vacuum F₀ (c := c)

include hν hS hp hQ hn r hP ha

theorem observed (hR : 1 < R) : ∃ u, Mode.Reads s d W₀ w₀
    (mul_pos h₀ (zero_lt_one.trans hR)) u :=
  Mode.exists_reads s hν hS hp hQ
    ((Pose.physical hν hS hp hQ hn r hP ha).outside _
      (lt_mul_of_one_lt_right h₀ hR) _)

theorem compare_sample (hρ : ρ ∈ Icc (2/5:ℝ) (11/5)) (hb : Polar.Placed z p₀ b₀ ρ)
    (hx : ∀ a : Test Q c, S₀ (vector j (a.circle d w₀ h₀)) = F₀ (vector j a))
    (hA : ∀ R : ℝ, ∀ h : 1 < R, ∀ u : E,
      Mode.Reads s d W₀ w₀ (mul_pos h₀ (zero_lt_one.trans h)) u →
      ∃ (A : Ward.Component Q Δ) (l : Spacing), l.val + 1 ≤ R ∧
        ∀ v ∈ Mode.core s c,
          ⟪u,v⟫_ℝ = ⟪column A 0 1 l ⟨R,zero_lt_one.trans h⟩,v⟫_ℝ) :
    Trial.Compared G j d hΔ hT z t p₀ b₀ ρ i o := by
  let R := (o+1)/b₀
  have hR : 1 < R := (one_lt_div hP.target.positive).mpr (hP.cuts.upper.trans (lt_add_one _))
  obtain ⟨u,hu⟩ := observed s hν hS hp hQ hn r hP ha hR
  obtain ⟨A,l,hl,hv⟩ := hA R hR u hu
  have he : R₀ * R = s₀ * (o+1) := by
    rw [mul_assoc,mul_div_cancel₀ _ hP.target.positive.ne']
  refine close hν hS hp hQ hn r hP ha hρ hb h₀ hx A fun a h => ?_
  rw [← he] at h
  exact outside_read s d h₀ (zero_lt_one.trans hR) hu A hl hv h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
