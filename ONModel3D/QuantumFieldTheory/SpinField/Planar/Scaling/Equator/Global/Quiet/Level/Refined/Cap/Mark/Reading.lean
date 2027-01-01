module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Path
import Mathlib.Tactic.Positivity

/-! Actual inner readings are regular on perturbed arcs of unit sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark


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
    {d : Scalar.Law Q c Δ} {a b : Test Q c} {w : ℂ}

open Metric
open Fast (vector)
open Scalar (generators generated Acts)
open Cap.Cross (Leg)
open Disk (pole circle_pos)

variable {B D : VonNeumannAlgebra H} {Ω x z : H} {V : Motion H} {K : Submodule ℂ H} {C : ℝ}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
local notation "L" => generated (generators j c)

open Read.Mix (direction norm_direction)
variable {α : ℂ} {q : ℝ}

open Arc (Supply path)
open Refined.Dyadic (step)
open Cap.Window (innerForm outerForm)
local notation "M" => placed (planeNet G.net) s

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)

omit [CompleteSpace H] in
theorem analytic {Z : ℝ → H} (h : AnalyticAt ℝ Z θ)
    (hΩ : ‖Ω‖ = 1) (hx : ‖Z θ‖ = 1) (hα : ‖α‖ ≤ 1/2) :
    AnalyticAt ℝ (trial Ω α ∘ Z) θ := by
  let T := (α • ContinuousLinearMap.id ℂ H).restrictScalars ℝ
  have hh : AnalyticAt ℝ (fun s => Ω + α • Z s) θ :=
    analyticAt_const.add ((T.analyticAt _).comp h)
  have hp := (by norm_num : (0:ℝ)<1/2).trans_le (lower hΩ hx hα)
  refine (Arc.normalize hh hp).congr (.of_forall fun t => ?_)
  rw [Function.comp_apply,trial,direction,← Complex.ofReal_inv]

include hν hS hp hQ hn hΔ g

variable [TopologicalSpace.SeparableSpace H] {p₀ : ℂ} {κ b₀ δ i o t : ℝ}

theorem reading (h : Supply G j d) (hlo : 1/2 < Δ)
    (r : Refined.Surface.State G x s) (hr : Read.Dyadic.Regional G)
    (f : Reservoir.Charts M G.vacuum U L q) (hc : Cross.Full g.half)
    (hx : ‖x‖ = 1) (ho : Refined.Reading.Ordinary M x G.vacuum κ)
    (hP : Pair M κ p₀ b₀ δ i o) (ht : 0 < t) (ha : Select.Aligned κ t (ball p₀ b₀))
    (hα : ‖α‖ ≤ 1/2) :
    Arc.Regular j d (innerForm M G.vacuum κ (step t) p₀ b₀ i o ∘ trial G.vacuum α) := by
  have hΩ := f.vacuum
  have hB := Quest.room (r.net.placed r.scale) hP.target.ratio
  obtain ⟨_,hF⟩ := Survey.front r hr hΩ hx ho hP hB.inside
  intro b hb w θ hθ
  have hg : b.Good θ := hθ.2.eq_or_lt.elim (fun he => he.symm ▸ hb)
    (fun hl => Arc.inside hb ⟨hθ.1,hl⟩)
  have h₀ := Arc.path_analytic hν hS hp hQ hn hΔ g w hg
    ⟨hθ.1,hθ.2.trans_lt (half_lt_self pi_pos)⟩
  obtain ⟨V,hV,hd,A,hA⟩ := regular hν hS hp hQ hn hΔ g h hlo r hr f hc hα w hg
  have hn' : ‖path j b d w θ‖ = 1 := by
    have hl := zero_lt_one.trans_le (Arc.one hν hS hp hQ hn d hΔ (Arc.point b d w θ))
    rw [path,vector,j.norm_map,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hl).le,
      inv_mul_cancel₀ hl.ne']
  have hh := analytic h₀ hΩ hn' hα
  have hf := (Survey.steady hF hA hV).criterion.rapid hh
  have hm := (Survey.criterion r hr hΩ hx ho hP ht ha hB hd hA hV).criterion.rapid hh
  have hz := Difference.analytic (analyticAt_const (v := (0:ℝ)) (x := θ))
  have hr' := hf.sub (hz.sub hm)
  rw [show (fun _ : ℝ => (0:ℝ)) = 0 from rfl,zero_sub,sub_neg_eq_add] at hr'
  exact hr'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
