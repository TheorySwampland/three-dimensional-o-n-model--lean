module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Origin.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Any two readings with the same enclosing vacuum row and local difference control coincide on every compact source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc


open Critical Critical.Interaction Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (Test Placement)
open scoped Topology InnerProductSpace Matrix

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A s R θ : ℝ}
    {G : Ground H} {U : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {d : Scalar.Law Q c Δ} {b : Test Q c} {w : ℂ}

open Metric
open Fast (vector)

local notation "M" => placed (planeNet G.net) s
local notation "B" => M (ball 0 6)
local notation "L" => Scalar.generated (Scalar.generators j c)

def Regular (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ) (F : H → ℝ) : Prop :=
  ∀ (b : Test Q c), b.Good (π/2) → ∀ w : ℂ, ∀ θ ∈ Ioc 0 (π/2),
    Difference.Rapid (F ∘ path j b d w) θ

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)

include hν hS hp hQ hn hΔ g

theorem match_disk (h : Supply G j d) (hs : 0 < s)
    (u : Cyclic B G.vacuum) (v : Cyclic (B).commutant G.vacuum)
    (a : Test Q c) (ha : Focus.Outside (s*6) (Relocate.moved 0 a.f)) :
    ‖vector j a‖ = 1 ∧ ∃ z ∈ L, Quarter.Pairs u v (vector j a) z 1 := by
  revert u v
  rw [Scalar.position hs,smul_zero]
  intro u v
  obtain ⟨D,hD,hd⟩ := Cross.bound a Δ
  obtain ⟨_,_,hact⟩ := h.action
  have hx : MemLp (fun z => exp (Level.reading d.unit a.f z)) 2 Q.toMeasure :=
    a.finite.ae_eq ((reading_ae d.unit _).symm.fun_comp exp)
  have hh := Origin.disk hν hS hp hQ hn d hΔ g hact (by positivity : 0 < s*6)
    u v hd hD ha (Fast.reads d a hd) hx
  rw [fieldSource,expVector_congr hx a.finite (reading_ae d.unit _)] at hh
  exact hh

theorem unique (h : Supply G j d) (hs : 0 < s)
    {u : Cyclic B G.vacuum} {v : Cyclic (B).commutant G.vacuum}
    {x : H} {F J : H → ℝ}
    (hF : Quest.Value u v L F x) (hJ : Quest.Value u v L J x)
    (hf : Regular j d F) (hj : Regular j d J) (a : Test Q c) :
    F (vector j a) = J (vector j a) := by
  obtain ⟨b,w,hb,he,ho⟩ := route j a d (show 0 < s*6 by positivity)
  let Z := path j b d w
  have hz : ∀ᶠ θ in 𝓝[>] (0:ℝ), ((F ∘ Z) - (J ∘ Z)) θ = 0 := by
    filter_upwards [ho] with θ hθ
    obtain ⟨h₀,z,hz,hh⟩ := match_disk hν hS hp hQ hn hΔ g h hs u v _ hθ
    exact sub_eq_zero.mpr (Complex.ofReal_injective ((hF _ _ hh h₀ hz).symm.trans
      (hJ _ _ hh h₀ hz)))
  have hh := Difference.through (fun θ hθ => (hf b hb w θ hθ).sub (hj b hb w θ hθ))
    (half_pos pi_pos) hz
  rw [Pi.sub_apply,Function.comp_apply,Function.comp_apply,he] at hh
  exact sub_eq_zero.mp hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
