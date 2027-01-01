module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Collar.Frame

/-! All physical readings and their compact approximations in one fixed magnetic chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar


open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open Equator.Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (space common)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Selection.Speed (spacing)
open Loop (patch)
open Loop.Ratio (radius)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {c Δ T t : ℝ} {G : Ground H} {x : H} {z : ℝ × ℝ}
    {J : space Q →ₗᵢ[ℂ] H} {d : Scalar.Law Q c Δ}

def sequence (J : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 1 ≤ T) (n : ℕ) :=
  J (source d.unit hΔ d.regular (zero_lt_one.trans_le hT) n)

local notation "L" => Scalar.generated (Scalar.generators J c)
local notation "M" => Table.net G z

structure Sample (G : Ground H) (J : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 1 ≤ T) (x : H) (z : ℝ × ℝ) (t : ℝ) : Prop where
  frame : Frame G J d
  state : Surface.State G x (Level.orbit z)
  slit : Read.Dyadic.Regional G
  unit : ‖x‖ = 1
  ordinary : Reading.Ordinary (Table.net G z) x G.vacuum (radius z)
  sequence_limit : Passage.SphereLimit G (sequence J d hΔ hT) x
  uniform : Passage.Uniform (Table.net G z) G.vacuum (sequence J d hΔ hT)
  decay : Dyadic.Decay (Table.net G z) x G.vacuum
  patch : z ∈ Loop.patch
  step : t ∈ Ioo (1:ℝ) 2
  pairs : ∀ (w : ℂ) (b : ℝ), Target (Table.net G z) (radius z) w b →
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ i o, Pair (Table.net G z) (radius z) w b δ i o

variable {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}

theorem Sample.disk [(Scalar.generated (Scalar.generators J c)).HasOrthogonalProjection] [TopologicalSpace.SeparableSpace H]
    (h : Sample G J d hΔ hT x z t) {w : ℂ} {b : ℝ}
    (hb : Target M (radius z) w b) (ha : Select.Aligned (radius z) t (ball w b)) :
    Input.Disk M L x G.vacuum (radius z) t w b := by
  obtain ⟨_,_,_,_,hc,hg⟩ := h.frame
  have m := h.state
  have hd := Read.Dyadic.detects m.net m.circles h.slit
  exact Input.disk (hg _ m.scale).2 m h.unit h.ordinary (hd.placed m.scale)
    (Rail.rings m.net m.circles h.slit m.scale) hc (zero_lt_one.trans h.step.1) ha
    (h.pairs w b hb) h.decay

theorem Sample.charge [TopologicalSpace.SeparableSpace H]
    (h : Sample G J d hΔ hT x z t) (hw : Weighted G (sequence J d hΔ hT) z t) :
    Polar.Charge G x z t := by
  obtain ⟨_,_,_,_,_,hg⟩ := h.frame
  exact Collar.charge h.state h.slit (hg _ h.state.scale).2.vacuum h.unit h.ordinary
    h.sequence_limit (zero_lt_one.trans h.step.1) h.uniform h.decay hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar
end
