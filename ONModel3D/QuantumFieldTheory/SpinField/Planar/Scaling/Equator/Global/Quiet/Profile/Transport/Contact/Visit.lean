module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Contact.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Fine
import Mathlib.Tactic.Linarith

/-! A common pointwise translation estimate for each sufficiently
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

theorem translate_point (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hU : Change.Uniform ν (Grid.gaussian ν k hk D) A C γ c H b)
    (hroot : Change.VaryRoot ν (Grid.gaussian ν k hk D) α κ A C γ c H b)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Construction.Mesh.Root.Nets.Planes ν α) (hη : 0 < η) (hP : 0 < P)
    (hu : Change.Rigid.More.Uniform 1 ν (Grid.Window.standard k hk) k D η P)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c₀ C₀)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ)
    {E : Correction Y F O f (signal (trajectory ν k hk D α κ A)) t₀}
    (hξ : E.β+E.β < ξ)
    (hf : Family g ν Y O' (fun t => vector (spacing t) (trajectory ν k hk D α κ A t))
      (signal (trajectory ν k hk D α κ A)) t₀ E.β τ X) (hO : O ⊆ O')
    (hd : 0 < d) (hg : 16*d ≤ g.c) :
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    ∃ L > (0:ℝ), ∃ ε > (0:ℝ), ∃ N : ℝ, ∀ y : Sample, Sample.Valid E y →
      N ≤ y.depth → y.ν ≤ ε →
      let M := atStep E y
      let l := exp (-(d*M))
      ∀ u ∈ Icc l 1, TranslatesPoint (atSample ν V X y (l^2)) u (L*exp (-(g.c*M/2))) := by
  intro V
  let U := trajectory ν k hk D α κ A
  have h₀ := (zero_lt_one.trans hA).le
  have he := Transport.physical_translation hν hk hp hA hsize hU hroot hc hr hη hP hu
    hc₀ hC₀ hρ hv h.power h.unit h.room hw (by norm_num : (0:ℝ) < 4)
  obtain ⟨B,hB,hl⟩ := located hν hk hp h₀ h.power h.unit h.room hw
  have hbound : 0 ≤ E.B :=
    (Discrete.signal_nonneg U t₀).trans (E.bound _ le_rfl)
  obtain ⟨L,hL,N,hcontact⟩ := Transport.contact hν
    (Transport.budget_pos g hB (by positivity : 0 < E.B+2)) g.cost_pos
  refine ⟨L,hL,?_⟩
  apply deep
  intro z hz ht hrate
  have hj : Tendsto (fun i => ((z i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hz i).depth_le) ht
  have hm := tendsto_atStep hz ht
  filter_upwards [span hξ hz ht hd hg,hm.eventually_ge_atTop 0,
    (tendsto_exp_atTop.comp (hm.const_mul_atTop hd)).eventually_ge_atTop N,
    hj.eventually he,hj.eventually hl,hj.eventually (Transport.symmetric (D := D) hν hk hp h₀),
    hj.eventually (Change.late h.unit 1),hf.eventually_sample hO (E := E) rfl hz ht hrate,
    size hz ht] with i hs hm₀ hy h₁ h₂ h₃ ht' hpr ha M l u hu'
  let R := atSample ν V X (z i) (l^2)
  have hu₀ : u ∈ Ioc (0:ℝ) 1 := ⟨(exp_pos _).trans_le hu'.1,hu'.2⟩
  have hle := div_le_div_of_nonneg_right hu'.1 (by norm_num : (0:ℝ) ≤ 64)
  have hloc : Located R.ν (U R.t) R.t u B := h₂ u hu₀ (hs.report.trans hle)
  have ht₁ : g.c*M ≤ R.t^ξ :=
    (mul_le_of_le_one_left hm₀ (g.rate_le ⟨g.rate,le_rfl⟩)).trans
      ((min_le_left ..).trans (rpow_le_rpow_of_exponent_le hs.time hξ.le))
  have htime : Transport.Time R u ξ (g.c*M) (d*M) :=
    ⟨hs.positive,hs.room,ht₁,by change 2*((z i).j:ℝ)^ξ ≤ (z i).j; linarith only [ht'],
      rfl,hu'.1,hu'.2⟩
  obtain ⟨h₄,h₅⟩ := htime.prepare hν hloc hB rfl hpr ha
    ⟨(hz i).1.1.le,(hz i).2.1⟩ (hs.inner.trans hle)
  intro x r hx hr
  exact hcontact (F := R) rfl h₁ htime hy hloc rfl h₃ h₄ h₅ hx hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
