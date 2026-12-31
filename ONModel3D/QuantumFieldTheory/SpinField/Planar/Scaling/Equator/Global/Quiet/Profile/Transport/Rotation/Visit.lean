module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Rotation.Prepare
import Mathlib.Tactic.Linarith

/-! Uniform dilation and rotational flux estimates for a sufficiently
deep visit, every intermediate hole, and every surrounding wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Filter Critical Real Set NonGaussian Stress.Fixed
open Construction Construction.Mesh
open Selection.Observation.Estimate
open Discrete (Raw vector signal)
open Discrete
open Discrete.Change.Coarse (trajectory)
open Selection.Speed (spacing)
open Peak Peak.Curvature
open Peak.Wall (Table Template)
open Primitive (Control Family)
open Window.Ramp.Budget.Plan.Scale (State)
open Transport (TranslatesPoint)
open scoped Topology

variable {ν : State} {k : ℕ} {α κ A ξ t₀ K D d τ η P C γ c H b c₀ C₀ ρ : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {X : ℝ → ℝ → ℝ → Observable}

theorem surface_laws (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ)
    {E : Correction Y F O f (signal (trajectory ν k hk D α κ A)) t₀}
    (hξ : E.β+E.β < ξ)
    (hf : Family g ν Y O' (fun t => vector (spacing t) (trajectory ν k hk D α κ A t))
      (signal (trajectory ν k hk D α κ A)) t₀ E.β τ X) (hO : O ⊆ O')
    (hd : 0 < d) (hg : 16*d ≤ g.c) (cost : Transport.Costs ν) :
    let U := trajectory ν k hk D α κ A
    let V := fun t => vector (spacing t) (U t)
    ∃ L > (0:ℝ), ∃ ε > (0:ℝ), ∃ N : ℝ, ∀ y : Sample, Sample.Valid E y →
      N ≤ y.depth → y.ν ≤ ε →
      let M := atStep E y
      let l := exp (-(d*M))
      ∀ u ∈ Icc l 1, Transport.Laws (atSample ν V X y (l^2)) u (U y.j) L cost := by
  intro U V
  obtain ⟨B,hB,hl⟩ := located hν hk hp hA h.power h.unit h.room hw
  have hbound : 0 ≤ E.B := (Discrete.signal_nonneg U t₀).trans (E.bound _ le_rfl)
  have hC := g.cost_pos
  refine ⟨Insertion.total g B (E.B+2),by unfold Insertion.total; positivity,?_⟩
  apply deep
  intro z hz ht _
  have hj : Tendsto (fun i => ((z i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hz i).depth_le) ht
  have hm := tendsto_atStep hz ht
  filter_upwards [span hξ hz ht hd hg,
    (tendsto_exp_atTop.comp (hm.const_mul_atTop hd)).eventually_ge_atTop cost.start,
    hj.eventually hl,hj.eventually (Transport.symmetric (D := D) hν hk hp hA),
    hj.eventually (Change.late h.unit 1),ht.eventually_ge_atTop (max τ (g.span/g.c))]
    with i hs hy h₂ h₃ ht' hdep M l u hu'
  let R := atSample ν V X (z i) (l^2)
  have hu₀ : u ∈ Ioc (0:ℝ) 1 := ⟨(exp_pos _).trans_le hu'.1,hu'.2⟩
  have hle := div_le_div_of_nonneg_right hu'.1 (by norm_num : (0:ℝ) ≤ 64)
  have hloc : Located R.ν (U R.t) R.t u B := h₂ u hu₀ (hs.report.trans hle)
  have ht₁ : g.c*M ≤ R.t^ξ :=
    (mul_le_of_le_one_left (show 0 ≤ M from nonneg_of_mul_nonneg_right hs.positive hd)
      (g.rate_le ⟨g.rate,le_rfl⟩)).trans
      ((min_le_left ..).trans (rpow_le_rpow_of_exponent_le hs.time hξ.le))
  have htime : Transport.Time R u ξ (g.c*M) (d*M) :=
    ⟨hs.positive,hs.room,ht₁,by change 2*((z i).j:ℝ)^ξ ≤ (z i).j; linarith only [ht'],
      rfl,hu'.1,hu'.2⟩
  have hL : τ ≤ (z i).L := (max_le_iff.mp hdep).1.trans (min_le_left ..)
  obtain ⟨ha,hb⟩ := le_min_iff.mp (le_min_iff.mp (max_le_iff.mp hdep).2).2
  have hb' := hb.trans (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ _)) _)
  have he := hf.primitive _ _ hL (fun s h => hO ((hz i).2.2.2.2 s h)) _ ha hb'
  refine Transport.laws (F := R) hν htime hy hloc hB (by positivity)
    rfl h₃ he ?_ (hs.inner.trans hle)
  intro r hr
  refine ⟨Peak.amplitude_nonneg hr.1.le E.nonneg E.bound ..,?_⟩
  unfold Peak.amplitude Peak.sigma
  have hm₀ := (div_pos g.span_pos g.rate).le
  linarith only [Selection.Speed.exponential_le hr.1.le E.nonneg E.bound (z i).j,
    Selection.Speed.error_le_one (zero_le_one.trans hs.time) E.β,
    Peak.boundary_le_one hr.1.le (sub_nonneg.mp (hm₀.trans ha)) (sub_nonneg.mp (hm₀.trans hb'))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
