module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the radius chosen by the visit to the available
free-wall interval, and retain the same actual lattice trajectory
at the two reciprocal radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Filter Critical Real Set NonGaussian Stress.Fixed
open Construction.Mesh (Parameters)
open Selection.Observation.Estimate
open Discrete (Raw vector signal)
open Discrete.Change.Coarse (trajectory)
open Selection.Speed (spacing error)
open Peak Peak.Curvature
open Peak.Wall (Table Template)
open Primitive (Control Family)
open Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Lattice (Window)
open Rigid.Special.Source.Lattice renaming frame → sampled
open scoped Topology

variable {ν : State} {k : ℕ} {α κ A ξ t₀ K D d τ : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {b : ℝ → ℝ} {z : ℕ → Sample} {X : ℝ → ℝ → ℝ → Observable}
    {E : Correction Y F O f b t₀}

structure Span (g : Control) (ξ t M y : ℝ) : Prop where
  time : 1 ≤ t
  large : 64 ≤ exp y
  positive : 0 ≤ y
  room : 16*y ≤ g.c*M
  upper : y ≤ t^ξ
  inner : exp (-(g.c*M)) ≤ exp (-y)/64
  report : error ξ t ≤ exp (-y)/64
  window : |log (exp y/64)+t-t| ≤ 1*t^ξ

theorem span (hβ : E.β + E.β < ξ) (hz : ∀ i, Sample.Valid E (z i))
    (ht : Tendsto (Sample.depth ∘ z) atTop atTop) (hd : 0 < d) (hg : 16*d ≤ g.c) :
    ∀ᶠ i in atTop, Span g ξ (z i).j (atStep E (z i)) (d * atStep E (z i)) := by
  have hm := tendsto_atStep hz ht
  have hj : Tendsto (fun i => ((z i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hz i).depth_le) ht
  filter_upwards [hj.eventually_ge_atTop 1,hm.eventually_ge_atTop 0,
    (tendsto_exp_atTop.comp (hm.const_mul_atTop hd)).eventually_ge_atTop 64]
    with i h₁ h₂ h₃
  let t := ((z i).j:ℝ)
  let M := atStep E (z i)
  let y := d*M
  have hy : 0 ≤ y := mul_nonneg hd.le h₂
  have hl : 16*y ≤ g.c*M := by
    unfold y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg h₂
  have hu : g.c*M ≤ t^ξ :=
    (mul_le_of_le_one_left h₂ (g.rate_le ⟨g.rate,le_rfl⟩)).trans
      ((min_le_left ..).trans (rpow_le_rpow_of_exponent_le h₁ hβ.le))
  have hh : 64 ≤ exp y := h₃
  have hm₀ : exp (-(g.c*M)) ≤ exp (-y)/64 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 64)]
    refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [hl,hy]
  refine ⟨h₁,hh,hy,hl,by linarith only [hu,hl,hy],hm₀,
    (exp_le_exp.mpr (neg_le_neg hu)).trans hm₀,?_⟩
  change |log (exp y/64)+t-t| ≤ 1*t^ξ
  rw [add_sub_cancel_right,one_mul,abs_of_nonneg (log_nonneg (by linarith only [hh] :
    1 ≤ exp y/64)),log_div (exp_pos _).ne' (by norm_num : (64:ℝ) ≠ 0),log_exp]
  linarith only [hl,hu,hy,log_nonneg (by norm_num : (1:ℝ) ≤ 64)]

theorem size (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop) :
    ∀ᶠ i in atTop, Sample.size E (z i) ∈ Icc 0 (E.B+2) := by
  filter_upwards [ht.eventually_ge_atTop 0] with i hi
  have hj := hi.trans (hz i).depth_le
  obtain ⟨hl,hr⟩ := le_min_iff.mp (le_min_iff.mp hi).2
  have hs := (hz i).1.1.le
  refine ⟨(hz i).size_pos.le,?_⟩
  unfold Sample.size Peak.amplitude Peak.sigma
  linarith only [Selection.Speed.exponential_le hs E.nonneg E.bound (z i).j,
    Selection.Speed.error_le_one hj E.β,boundary_le_one hs (sub_nonneg.mp hl)
      ((Nat.cast_le.mpr (Nat.le_succ _)).trans (sub_nonneg.mp hr))]

theorem windows (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ) :
    let U := trajectory ν k hk D α κ A
    ∃ C > (0:ℝ), ∀ᶠ t : ℝ in atTop, ∀ {M y : ℝ}, Span g ξ t M y →
      Located ν (U t) t (exp (-y)) C ∧ Located ν (U t) t 1 C ∧
      Ward.price₃ (U t) (log (exp y/64)+t) ≤ C := by
  intro U
  obtain ⟨H,hH,hk'⟩ := located hν hk hp hA h.power h.unit h.room hw
  obtain ⟨C,hc⟩ := hw 1 one_pos
  refine ⟨max H C,hH.trans_le (le_max_left ..),?_⟩
  filter_upwards [hk',hc] with t hl hm M y hy
  have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr hy.positive)
  have he (u) (hu : u ∈ Ioc (0:ℝ) 1) (hh : exp (-y) ≤ u) :
      Located ν (U t) t u (max H C) := by
    have h₀ := hl u hu (hy.report.trans (div_le_div_of_nonneg_right hh (by norm_num)))
    exact {h₀ with price := h₀.price.trans (le_max_left ..)}
  exact ⟨he _ ⟨exp_pos _,h₁⟩ le_rfl,he _ ⟨one_pos,le_rfl⟩ h₁,
    (hm _ hy.window).trans (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
end
