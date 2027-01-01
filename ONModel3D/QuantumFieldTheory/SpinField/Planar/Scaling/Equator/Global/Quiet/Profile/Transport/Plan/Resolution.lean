module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plan.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a sufficiently deep visit the moving mesh both resolves the smoothing
window and stays inside the innermost radius used in the contact estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

open Critical NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Insertion (expense Pricing)
variable {ν : State} {B : ℝ} {s : Scales} {c : Costs ν} {κ : Primitive.Control}
    {σ : ℝ} {D N : ℕ → ℝ}

open Insertion (Frame)
open Frame (Shell)
open Selection.Observation.Estimate.Discrete (Raw)
variable {Λ : Shell ν B κ} {Y : ℕ → Observable} {V : ℕ → Fin 3 → Observable}
    {U : ℕ → Raw} {J L A H C : ℝ}

open Rigid.Special.Final (Rates)
open Rigid.Special.Source (Room)
variable {δ δ₀ C₀ : ℝ} {a : Record ν B κ} {r₀ : Rates}

open Insertion (Edge)
variable {i : ℕ} {t : ℝ}

theorem gradients : ∃ A ≥ (1:ℝ), Edge A ∧ Mixed A := by
  obtain ⟨K,hK,h⟩ := Insertion.edge
  obtain ⟨L,hL,l⟩ := mixed_cut
  refine ⟨max 1 (max K L),le_max_left ..,fun u hu x y =>
    (h u hu x y).trans ?_,fun u hu x y z => (l u hu x y z).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) hu.le) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((le_max_right ..).trans (le_max_right ..)) (sq_nonneg _)) (norm_nonneg _)) (norm_nonneg _)

theorem Scales.smooth (s : Scales) (ht : ∀ᶠ i in atTop, 16*s.b*s.deep i ≤ T i) :
    Tendsto (fun i => (s.small i)^2*exp (T i)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_exp_atTop.comp (s.large.const_mul_atTop (show 0 < 14*s.b by
      linarith only [s.b_pos])))
  filter_upwards [ht] with i hi
  change exp (14*s.b*s.deep i) ≤ exp (-(s.b*s.deep i))^2*exp (T i)
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [hi]

structure Resolution (a : Record ν B κ) (s : Scales) (i : ℕ) (t : ℝ) : Prop where
  time : 0 ≤ t
  unit : s.small i ≤ 1/128
  window : 128 ≤ s.window i
  space : a.c.needed*s.small i ≤ s.region i
  last : 8*s.region i ≤ 1
  room : a.g.factor*(s.small i)^2 ≤ s.small i/128
  large : (a.g.depthBound:ℝ) ≤ (s.small i)^2*exp t
  screen : (a.m:ℝ) ≤ (s.small i)^2*exp t
  fine : 4*a.A ≤ s.small i*exp t
  depth : (a.n:ℝ) ≤ exp t
  width : 1280*(a.k:ℝ)*s.size i ≤ s.window i

theorem resolution (a : Record ν B κ) (s : Scales)
    (ht : ∀ᶠ i in atTop, 16*s.b*s.deep i ≤ T i) :
    ∀ᶠ i in atTop, Resolution a s i (T i) := by
  have hm := s.smooth ht
  have hh : Tendsto T atTop atTop := tendsto_atTop_mono' atTop ht
    (s.large.const_mul_atTop (by linarith only [s.b_pos]))
  have hl := ((s.small_rate.pow 2).left a.g.factor_pos).sooner
    (s.small_rate.div_const (by norm_num : (0:ℝ)<128)) s.large
    (by norm_num; linarith only [s.b_pos])
  filter_upwards [hh.eventually_ge_atTop 0,
    s.small_rate.small s.large (neg_lt_zero.mpr s.b_pos) (by norm_num : (0:ℝ)<1/128),
    s.window_top.eventually_ge_atTop 128,s.apertures _ a.radius,
    (s.region_rate.left (by norm_num : (0:ℝ)<8)).small s.large (by linarith only [s.w_pos])
      one_pos,hl,hm.eventually_ge_atTop a.g.depthBound,hm.eventually_ge_atTop a.m,
    hm.eventually_ge_atTop (4*a.A),(tendsto_exp_atTop.comp hh).eventually_ge_atTop a.n,
    s.separation (1280*a.k+1) (by positivity)] with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  have hx := s.small_rate.positive i
  have hw : (s.small i)^2 ≤ s.small i := by nlinarith only [hx,h₂]
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉.trans (mul_le_mul_of_nonneg_right hw (exp_pos _).le),
    h₁₀,(mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (s.size_rate.positive i).le).trans h₁₁⟩

variable {Y₀ : Observable} {V₀ : Fin 3 → Observable}

theorem Resolution.fine_grid (h : Resolution a s i t) (Y : Observable) (V : Fin 3 → Observable) :
    Fine (chart ν t (s.small i) Y V) a.g (s.small i/128) :=
  ⟨h.time,pow_pos (s.small_rate.positive i) _,h.large,h.room,by linarith only [h.unit]⟩

theorem Resolution.mesh (h : Resolution a s i t) (ha : 1 ≤ a.A) (he : Edge a.A) (hm : Mixed a.A)
    (hl : 128 ≤ s.small i*exp t) (Y : Observable) (V : Fin 3 → Observable) :
    Mesh (chart ν t (s.small i) Y V) (s.small i) a.A := by
  refine ⟨he,hm,ha,hl,?_⟩
  change 4*(a.A/s.small i*(1/exp t)) ≤ 1
  have hp := s.small_rate.positive i
  field_simp
  exact h.fine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
