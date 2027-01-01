module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Trial.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A comparison of the real vacuum response on strictly exterior tests already gives the two-leg reading on every compact positive source of the given grid. -/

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

theorem interpret [TopologicalSpace.SeparableSpace H]
    [(generated (generators j c)).HasOrthogonalProjection]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j d hΔ hT x z t)
    (hP : Pair M (radius z) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius z) t (ball p₀ b₀))
    (A : Ward.Component Q Δ) (hreg : Trial.Regular d (A.diagonal w₀ R₀))
    (hw : ∀ a : Test Q c, Trial.Away w₀ (s₀*(o+1)) a →
      (Echo.amplitude j G.vacuum F₀ a).re = A.response w₀ R₀ c a.f a.support)
    (a : Test Q c) : F₀ (vector j a) = A.diagonal w₀ R₀ a := by
  obtain ⟨_,_,_,_,_,hresp⟩ := r.record.disk hP.target ha
  have hF : Trial.Regular d (F₀ ∘ vector j) := (hresp.extension hP).regular
  refine Trial.unique hF hreg (z := w₀) (R := s₀*(o+1)) ?_ a
  have m := r.record.sample
  obtain ⟨U,k,g,hc,_,f⟩ := m.frame
  have hs := m.state.scale
  have h₁ := Rail.rings m.state.net m.state.circles m.slit hs
  have h₂ := (Read.Dyadic.detects m.state.net m.state.circles m.slit).placed hs
  have h₃ := (Signal.sides (f _ hs).2 h₁ h₂ m.state m.unit m.ordinary hP
    (zero_lt_one.trans m.step.1) ha).1 (o+1) (lt_add_one _)
  rw [Scalar.position hs] at h₃
  have hk := r.kept
  unfold Table.net at hk
  rw [Scalar.position hs,smul_zero] at hk
  have hk' := kept g (Pose.polar_one g (mul_pos hs (by norm_num : (0:ℝ) < 6)) hk)
  have hR := mul_pos hs ((hP.target.positive.trans hP.cuts.upper).trans (lt_add_one _))
  obtain ⟨e,_⟩ := Cross.disk g hc (s₀ • p₀) hR
  obtain ⟨Y,_,hY⟩ := h₃ e.cyclic e.dual
  exact compare hν hS hp hQ hn hΔ g r.record.supply hk' A _ hR
    (mul_lt_mul_of_pos_left (hP.cuts.upper.trans (lt_add_one _)) hs) hY.reads hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
