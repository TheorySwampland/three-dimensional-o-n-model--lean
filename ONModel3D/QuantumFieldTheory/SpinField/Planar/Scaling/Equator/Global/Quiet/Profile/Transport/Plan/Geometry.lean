module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plan.Choice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic scale comparisons along a visit. The support radius
and its logarithmic allowance are chosen on the slowest scale. -/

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

theorem Factor.constant (M : ℕ → ℝ) (hk : 0 < K) : Factor M 0 (fun _ => K) :=
  ⟨K,hk,fun _ => by rw [zero_mul,exp_zero,mul_one]⟩

theorem Factor.large (h : Factor M x f) (hM : Tendsto M atTop atTop) (hx : 0 < x) :
    Tendsto f atTop atTop := by
  obtain ⟨C,hC,hc⟩ := h
  rw [show f = fun i => C*exp (x*M i) from funext hc]
  exact (tendsto_exp_atTop.comp (hM.const_mul_atTop hx)).const_mul_atTop hC

theorem Factor.small (h : Factor M x f) (hM : Tendsto M atTop atTop)
    (hx : x < 0) (hk : 0 < K) : ∀ᶠ i in atTop, f i ≤ K :=
  h.sooner (constant M hk) hM hx

namespace Scales

variable (s : Scales)

theorem size_top : Tendsto s.size atTop atTop := s.size_rate.large s.large s.positive

theorem window_top : Tendsto s.window atTop atTop := s.window_rate.large s.large s.w_pos

theorem separation (K : ℝ) (hK : 0 < K) : ∀ᶠ i in atTop, K*s.size i ≤ s.window i :=
  (s.size_rate.left hK).sooner s.window_rate s.large (by linarith only [s.first,s.annular,s.q_pos])

theorem apertures (K : ℝ) (hK : 0 < K) :
    ∀ᶠ i in atTop, K*s.small i ≤ s.region i :=
  (s.small_rate.left hK).sooner s.region_rate s.large (by linarith only [s.mesh,s.w_pos])

theorem middle (K : ℝ) (hK : 0 < K) :
    ∀ᶠ i in atTop, s.magnetic i ≤ K*s.hole i :=
  s.magnetic_rate.sooner (s.hole_rate.left hK) s.large (by linarith only [s.second,s.w_pos])

theorem smallest (K : ℝ) (hK : 0 < K) :
    ∀ᶠ i in atTop, s.small i ≤ K*s.gate i :=
  s.small_rate.sooner (s.gate_rate.left hK) s.large (by linarith only [s.mesh,s.w_pos])

end Scales

structure Arrangement (s : Scales) (Λ : Shell ν B κ) (C : ℝ) (i : ℕ) : Prop where
  time : 0 ≤ s.deep i
  unit : 1 ≤ s.size i
  space : s.size i + 1 ≤ s.window i
  thin : 34*s.small i ≤ 1
  separate : 4*s.hole i+4*s.small i ≤ C*s.hole i
  room : 4*(C*s.hole i) ≤ 1
  margin : Λ.W*(4*(C*s.hole i)) ≤ 1/8
  outer : s.hole i ≤ Λ.μ
  inner : s.small i ≤ Λ.μ*s.gate i
  central : 4*s.gate i+34*s.small i ≤ s.magnetic i
  special : 4096*s.gate i ≤ s.magnetic i
  split : s.magnetic i ≤ Shell.δ*s.hole i
  small : 10^8*s.magnetic i ≤ 1
  nested : 4*s.gate i+34*s.small i ≤ s.hole i
  marked : 8*s.hole i ≤ 1

theorem arrange (s : Scales) (Λ : Shell ν B κ) (hC : 8 ≤ C) :
    ∀ᶠ i in atTop, Arrangement s Λ C i := by
  have hc : 0 < C := by linarith only [hC]
  have hw : 0 < Λ.W := by linarith only [Λ.wide.2]
  have hd : 0 < Shell.δ := by unfold Shell.δ; norm_num
  filter_upwards [s.large.eventually_ge_atTop 0,s.size_top.eventually_ge_atTop 1,
    s.separation 2 two_pos,s.small_rate.small s.large (neg_lt_zero.mpr s.b_pos)
      (by norm_num : (0:ℝ)<1/34),
    s.hole_rate.small s.large (neg_lt_zero.mpr s.q_pos) Λ.fraction.1,
    s.smallest _ Λ.fraction.1,s.middle _ hd,
    (s.magnetic_rate.left (by norm_num : (0:ℝ)<10^8)).small s.large
      (by linarith only [s.w_pos]) one_pos,
    (s.hole_rate.left hc).small s.large (neg_lt_zero.mpr s.q_pos) (by norm_num : (0:ℝ)<1/4),
    ((s.hole_rate.left hc).left (show 0 < Λ.W*4 by positivity)).small s.large
      (neg_lt_zero.mpr s.q_pos) (by norm_num : (0:ℝ)<1/8)]
    with i ht hu hR h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hp := s.hole_rate.positive i
  have hm := s.magnetic_rate.positive i
  have hg := s.gate_rate.positive i
  have hx := mul_le_mul_of_nonneg_right (fraction_small Λ) hg.le
  have he : 4*s.gate i+34*s.small i ≤ s.magnetic i := by
    have ha : (10:ℝ)^5*s.gate i = s.magnetic i := by unfold Scales.gate; field_simp
    linarith only [ha,h₃,hx,hg]
  have hn := h₄.trans (local_radius (s := s.hole i)
    ⟨hp,by linarith only [h₂,fraction_small Λ]⟩).2.2
  refine ⟨ht,hu,by linarith only [hu,hR],by linarith only [h₁],?_,?_,?_,h₂,h₃,he,
    ?_,h₄,h₅,he.trans hn,by linarith only [h₂,fraction_small Λ]⟩
  · linarith only [he,hn,hg,hp,mul_le_mul_of_nonneg_right hC hp.le]
  · linarith only [h₆]
  · linarith only [h₇]
  unfold Scales.gate
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
