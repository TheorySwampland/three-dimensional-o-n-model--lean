module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interior and exterior disk preparation for a positive compact magnetic probe and equality of the two vacuum responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent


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
    {d : Scalar.Law Q c Δ} {b₀ : Test Q c} {w : ℂ}

open Metric
open Fast (vector)
open Cap.Window (innerForm outerForm)
open Cap.Local (response)

local notation "M" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

variable {p₀ : ℂ} {x : H} {κ b δ i o t : ℝ}

theorem compact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)
    (h : Arc.Supply G j d) (m₀ : Seamless M)
    (a : Test Q c) (R : ℝ) :
    ∃ C : ℝ, Fast.Ready (M (ball 0 R)) G.vacuum (vector j a) C := by
  obtain ⟨A,hA,ha⟩ := Cross.bound a Δ
  have h₁ : ContinuousOn (fun x : Point 2 => (x 2+R)/x 0) (tsupport ⇑a.f) :=
    ((continuous_apply _).add_const _).continuousOn.div (continuous_apply _).continuousOn
      (fun x hx => (a.upper _ hx).ne')
  obtain ⟨B,hB⟩ := (a.support.image_of_continuousOn h₁).bddAbove
  let D := max 1 B
  have hD : 1 ≤ D := le_max_left ..
  have hD' := zero_lt_one.trans_le hD
  obtain ⟨_,_,hact⟩ := h.action
  obtain ⟨C,hC⟩ := Fast.disk hν hS hp hQ hn d hΔ g m₀ hact hA
    (show D⁻¹ ∈ Ioc (0:ℝ) 1 from ⟨inv_pos.mpr hD',inv_le_one_of_one_le₀ hD⟩) R
  refine ⟨C,hC a ha (fun x hx => ?_)⟩
  rw [inv_mul_le_iff₀ hD',mul_one]
  exact (hB ⟨_,hx,rfl⟩).trans (le_max_right ..)

theorem outer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)
    (h : Arc.Supply G j d) (m₀ : Seamless M)
    (hc : Corner.Circles G)
    (hg : Disk.Reflections d.scales d.conformal d.plane G j)
    (a : Test Q c) (p₀ : ℂ) (hR : 0 < R) :
    ∃ C : ℝ, Fast.Ready (M (ball p₀ R)).commutant G.vacuum (vector j a) C := by
  obtain ⟨u,hu,hj,he⟩ := hg p₀ one_pos
  obtain ⟨C,hC⟩ := compact hν hS hp hQ hn hΔ g h m₀ (a.circle d p₀ one_pos) (1/R + dist p₀ 0)
  refine ⟨C,Fast.Ready.transport u hu ?_ ?_ hC⟩
  · have hh : p₀ ∉ Read.Cut.outer p₀ R := fun h => h (mem_closedBall_self hR.le)
    rw [Read.Price.disk m₀ hc p₀ hR,he (Read.Cut.outer p₀ R) isClosed_closedBall.isOpen_compl hh]
    exact m₀.planar.isotone ((Rail.inside hR).trans
      (ball_subset_ball' le_rfl))
  rw [vector,vector,hj,map_smul,← Scalar.Test.circle_wave,LinearIsometryEquiv.norm_map]

theorem probe [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)
    (h : Arc.Supply G j d)
    (m : Refined.Surface.State G x s)
    (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (hg : Disk.Reflections d.scales d.conformal d.plane G j)
    (p : Pair W κ p₀ b δ i o) (a : Test Q c) (l : ℕ → ℝ) :
    response (innerForm W G.vacuum κ l p₀ b i o) G.vacuum (j a.wave) =
      response (outerForm W G.vacuum κ l p₀ b i o) G.vacuum (j a.wave) := by
  have hs := m.scale
  obtain ⟨C,hC⟩ := compact hν hS hp hQ hn hΔ g h m.net a (s*6)
  obtain ⟨D,hD⟩ := outer hν hS hp hQ hn hΔ g h m.net m.circles hg a (s • p₀) (mul_pos hs p.cuts.pos)
  have h₁ : Fast.Ready (W (ball 0 6)) G.vacuum (vector j a) C := by
    rw [Scalar.position hs,smul_zero]
    exact hC
  have h₂ : Fast.Ready (W (ball p₀ i)).commutant G.vacuum (vector j a) D := by
    rw [Scalar.position hs]
    exact hD
  have hl : W (ball p₀ o) ≤ W (ball 0 6) :=
    ((m.net.placed hs).planar.isotone p.room).trans
      (Quest.room (m.net.placed hs) p.target.ratio).inside
  have h₃ : Both (W (ball p₀ i)) (W (ball p₀ o)) (vector j a) G.vacuum :=
    ⟨mono (rate h₁.prepares) hl,rate h₂.prepares⟩
  have h₄ := h₃.smul (‖a.wave‖:ℂ)
  have hv := zero_lt_one.trans_le (Arc.one hν hS hp hQ hn d hΔ a)
  rw [vector,map_smul,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hv.ne',
    Complex.ofReal_one,one_smul] at h₄
  exact agree m hr hΩ p h₄ l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent
end
