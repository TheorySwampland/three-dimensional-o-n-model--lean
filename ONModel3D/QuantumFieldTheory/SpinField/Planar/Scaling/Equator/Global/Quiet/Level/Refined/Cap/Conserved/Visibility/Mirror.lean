module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Upper

/-! Inverting a positive interior test produces an allowed exterior reading. The radial chart then kills its exponential against any invisible direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility

open Critical QFTInfra.Foundation Filter MeasureTheory
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial (Good state)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom Interior packet radial raw)
open Plane.Vertex (Joint unit chart)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ c : ℝ} {a : Test Q c} {n : ℕ}
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
variable (s : Radial.System Q Δ)


open Stress.Multiple.Expansion.Window (kelvin_acts)
open Cayley (Far)
variable (d : Scalar.Law Q c Δ)

theorem twice (a : Test Q c) : Cayley.radial d (Cayley.radial d a) = a := by
  refine Test.ext ?_
  change Channel.shape false (Cayley.radial d (Cayley.radial d a)).f = Channel.shape false a.f
  rw [← Channel.radial_shape d,← Channel.radial_shape d]
  exact (kelvin_acts Δ).twice (Channel.good false a)

theorem far {f : RealTest} (hf : Upper f) : Far (Cayley.radial d (hf.test d)) := by
  let a := hf.test d
  intro x hx
  change x ∈ tsupport ⇑(Channel.shape false (Cayley.radial d a).f) at hx
  rw [← Channel.radial_shape d] at hx
  obtain ⟨y,hy,rfl⟩ := (kelvin_acts Δ).support (Channel.good false a) hx
  have hn := (Channel.good false a).nonzero hy
  have hi := (one_lt_inv₀ (Stress.Geometry.radius_pos hn)).mpr (hf.support y hy).2
  change 1 < radius (QFTInfra.CFT.inversion y) ^ 2
  rw [Stress.Insertion.Radial.inv_radius hn]
  exact one_lt_pow₀ hi (by decide)

include d in
theorem vanish (h : Joint Q) (z : E)
    (hz : ∀ (a : Test Q c) (ha : Far a), ⟪Channel.output s false ha,z⟫ = 0)
    {f : RealTest} (hf : Upper f) :
    (∫ ω, chart s h 0 unit z ω * Real.exp (Level.value (c/gain Q) f ω) ∂μ) = 0 := by
  have he := hz _ (far d hf)
  rw [← Channel.common s d false,← Plane.Vertex.chart_inner s 0 unit h] at he
  change ⟪Channel.record s false (Cayley.radial d (Cayley.radial d (hf.test d))),_⟫ = 0 at he
  rw [twice] at he
  change ⟪Ward.packet s c f hf.compact,chart s h 0 unit z⟫ = 0 at he
  rw [L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [Ward.packet_ae s c f hf.compact] with ω hω
  rw [Real.inner_apply,hω,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility
end
