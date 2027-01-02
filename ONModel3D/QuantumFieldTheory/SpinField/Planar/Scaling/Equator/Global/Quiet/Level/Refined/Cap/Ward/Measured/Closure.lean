module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Measured.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Fixed

/-! The normal magnetic reading in every strictly larger concentric
disk lies in the closure of the real quarter rows. The witnesses
are those of the original measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Measured

open Critical Critical.Interaction Filter Set Metric MeasureTheory
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Scalar (Test Placement generated generators)
open Loop.Ratio (radius)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {Q : FieldLaw 2} {c Δ B : ℝ} {s : Radial.System Q Δ} {e : Scalar.Law Q c Δ}
    {j : space Q →ₗᵢ[ℂ] H} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hB : 1 ≤ B}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {x : H} {z : ℝ × ℝ}
    {t b₀ δ i o : ℝ} {p₀ : ℂ}
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "C₀" => Mode.core s c
local notation "M₀" => Table.net G z
local notation "D₁" => planeNet G.net (ball 0 1)
local notation "w₀" => Level.orbit z • p₀
local notation "R₀" => Level.orbit z * b₀
local notation "F₀" => Window.innerForm M₀ G.vacuum (radius z) (Dyadic.step t) p₀ b₀ i o
local notation "W₀" => Echo.amplitude j G.vacuum F₀ (c := c)
variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0:Field 2))
    (sample : Echo.Sample G j e hΔ hB x z t)
    (hP : Pair (Table.net G z) (radius z) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius z) t (ball p₀ b₀))
local notation "h₀" => mul_pos sample.record.sample.state.scale hP.target.positive

include hν hS hp hQ hn sample hP ha

variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    {P : Mode.Embedding s e j} {y : H} {r : ℝ}

theorem closed (hr : r ∈ Ioo (0:ℝ) 1)
    (hy : Observer.Normal P W₀ w₀ (div_pos h₀ hr.1) y) :
    y ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure := by
  obtain ⟨U,k,g,hc,_⟩ := sample.record.sample.frame
  have hs := sample.record.sample.state.scale
  have he := sample.kept
  unfold Table.net at he
  rw [Scalar.position hs,smul_zero] at he
  have hk := Pose.polar_one g (mul_pos hs (by norm_num : (0:ℝ)<6)) he
  have hz : IsClosed (generated (generators j c) : Set H) := isClosed_closure
  let : CompleteSpace (generated (generators j c)) := hz.completeSpace_coe
  have hR : R₀ < R₀/r := (lt_div_iff₀ hr.1).mpr (mul_lt_of_lt_one_right h₀ hr.2)
  have ht := (sample.disk hν hS hp hQ hn hP ha).1.inside _ ((lt_div_iff₀' hs).mpr hR)
  unfold Table.net at ht
  rw [Scalar.position hs,mul_div_cancel₀ _ hs.ne'] at ht
  exact hy.closed u v g hc hk ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Measured
end
