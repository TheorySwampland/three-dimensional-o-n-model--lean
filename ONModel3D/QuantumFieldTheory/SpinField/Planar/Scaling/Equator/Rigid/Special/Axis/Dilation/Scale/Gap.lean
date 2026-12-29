module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Result
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two-sided bounds of the dilation group at complex time on local vectors
moved to the upper half-plane. A rescaling of the height gives a factorial
bound for the iterated velocities of a local vector after a heat time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground StandardAt smooth_differentiable smooth_real low_contract)
open Complex Filter Set Metric
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite
open scoped Topology ComplexConjugate Nat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ s r t B : ℝ} {x y : E} {z : ℂ}

/-- Entire functions that agree on the real axis are equal. -/
theorem entire_unique {f g : ℂ → E} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ t : ℝ, f t = g t) (z : ℂ) : f z = g z := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun he => ht (ofReal_eq_zero.mp he)
  exact congrFun (AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun w _ => hf.analyticAt w)
    (fun w _ => hg.analyticAt w) (ht.frequently (Frequently.of_forall h))) z

namespace Speed

variable (h : Speed G T) (S : Space G T R)

include h S

private theorem exchange (n m : ℕ) (w : ℂ) (x : E) :
    UniqueCFT.Modular.Inclusion.smooth (standard h.future.1 h.future.2) n w
        (low (standard h.past.1 h.past.2) m x) =
      low (standard h.future.1 h.future.2) n
        (UniqueCFT.Modular.Inclusion.smooth (standard h.past.1 h.past.2) m (-w) x) := by
  refine entire_unique ((smooth_differentiable _ n).clm_apply (differentiable_const _))
    ((low _ n).differentiable.comp (((smooth_differentiable _ m).comp differentiable_neg).clm_apply
      (differentiable_const x))) (fun t => ?_) w
  change UniqueCFT.Modular.Inclusion.smooth _ n (t:ℂ) _ =
    low _ n (UniqueCFT.Modular.Inclusion.smooth _ m (-(t:ℂ)) x)
  rw [← ofReal_neg, smooth_real, smooth_real, h.opposite S, motion_low_apply]

/-- The dilation group is bounded on a complex band around the real axis. -/
theorem band (hρ : 0 < ρ) (hg : (x,y) ∈ Pair.graph (G.net.alg (core ρ)) G.vacuum)
    (hz : 0 ≤ z.im) (hz' : ‖z‖ ≤ 2*ρ) {w : ℂ} (hw : |w.im| ≤ z.im/ρ/20) (n : ℕ) :
    ‖UniqueCFT.Modular.Inclusion.smooth (standard h.future.1 h.future.2) n w
      (S.clock.act z x)‖ ≤ max ‖x‖ ‖y‖ := by
  rcases le_total 0 w.im with h₀ | h₀
  · exact h.future_tail S hρ hg hz hz' h₀ ((le_abs_self _).trans hw) n
  · have hl := low_tendsto (standard h.past.1 h.past.2) (S.clock.act z x)
    refine le_of_tendsto' (((UniqueCFT.Modular.Inclusion.smooth
      (standard h.future.1 h.future.2) n w).continuous.tendsto _).comp hl).norm fun m => ?_
    rw [Function.comp_apply, h.exchange S]
    refine (low_contract _ n _).trans (h.past_tail S hρ hg hz hz' ?_ ?_ m)
    · rw [neg_im]; linarith
    · rw [neg_im]; exact (neg_le_abs _).trans hw

theorem germ_velocity (hx : Germ G T x) : Germ G T (velocity (flow h.future) x) := by
  simpa using h.step S hx 0

theorem germ_iterate (hx : Germ G T x) (m : ℕ) :
    Germ G T ((velocity (flow h.future))^[m] x) := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact h.germ_velocity S ih

theorem iterate_derivative (hx : Germ G T x) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t => motion (standard h.future.1 h.future.2) t
        ((velocity (flow h.future))^[m] x))
      (motion (standard h.future.1 h.future.2) t ((velocity (flow h.future))^[m+1] x)) t := by
  obtain ⟨ρ, hρ, y, hl⟩ := h.germ_iterate S hx m
  rw [Function.iterate_succ_apply']
  exact derivative_at (velocity_deriv (h.mem hρ hl)) t

omit h S in
/-- A small complex rescaling keeps a point high in the half-plane. -/
private theorem scaled_point (hρ : 0 < ρ) (hz : 0 < z.im) (hz' : ‖z‖ ≤ ρ) {r : ℂ}
    (hr : ‖r‖ ≤ z.im/(40*ρ)) :
    z.im/2 ≤ (Complex.exp (-r) * z).im ∧ ‖Complex.exp (-r) * z‖ ≤ 2*ρ := by
  have hi : z.im ≤ ρ := (le_abs_self _).trans ((abs_im_le_norm z).trans hz')
  have h₁ : z.im/(40*ρ) ≤ 1/40 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he : ‖Complex.exp (-r) - 1‖ ≤ 2*‖r‖ := by
    simpa using Complex.norm_exp_sub_one_le (x := -r) (by rw [norm_neg]; linarith)
  have hd : ‖Complex.exp (-r) * z - z‖ ≤ z.im/20 := by
    rw [show Complex.exp (-r) * z - z = (Complex.exp (-r) - 1) * z by ring, norm_mul]
    refine (mul_le_mul he hz' (norm_nonneg _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr zero_le_two) hρ.le).trans_eq ?_
    field_simp
    norm_num
  constructor
  · have ha := (abs_im_le_norm (Complex.exp (-r) * z - z)).trans hd
    rw [sub_im, abs_le] at ha
    linarith [ha.1]
  · have ht := norm_add_le (Complex.exp (-r) * z - z) z
    rw [sub_add_cancel] at ht
    linarith

/-- Factorial bounds for the iterated velocities after a heat time. -/
theorem gap (hρ : 0 < ρ) (hl : Local G T ρ x y) (hz : 0 < z.im) (hz' : ‖z‖ ≤ ρ) (m : ℕ) :
    ‖S.clock.act z ((velocity (flow h.future))^[m] x)‖ ≤
      max ‖x‖ ‖y‖ * m ! * (40*ρ/z.im)^m := by
  let K := standard h.future.1 h.future.2
  let r₀ := z.im/(40*ρ)
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have hx : Germ G T x := ⟨ρ, hρ, y, hl⟩
  let g (n : ℕ) (r : ℂ) : E :=
    UniqueCFT.Modular.Inclusion.smooth K n r (S.clock.act (Complex.exp (-r) * z) x)
  have hg (n : ℕ) (r : ℂ) (hr : ‖r‖ ≤ r₀) : DifferentiableAt ℂ (g n) r := by
    have hp := (scaled_point hρ hz hz' hr).1
    have hc : DifferentiableAt ℂ (fun w => S.clock.act w x) (Complex.exp (-r) * z) :=
      (S.clock.upper x).hol.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds
        (show 0 < (Complex.exp (-r) * z).im by linarith))
    exact ((smooth_differentiable K n) r).clm_apply
      (DifferentiableAt.comp r hc (f := fun r => Complex.exp (-r) * z) (by fun_prop))
  have hb (n : ℕ) (r : ℂ) (hr : ‖r‖ ≤ r₀) : ‖g n r‖ ≤ max ‖x‖ ‖y‖ := by
    obtain ⟨h₁,h₂⟩ := scaled_point hρ hz hz' hr
    refine h.band S hρ hl.graph (by linarith) h₂ ((abs_im_le_norm r).trans (hr.trans ?_)) n
    unfold r₀
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hd (n m : ℕ) (t : ℝ) (ht : |t| < r₀) : iteratedDeriv m (g n) t =
      low K n (S.clock.act z (motion K t ((velocity (flow h.future))^[m] x))) := by
    induction m generalizing t with
    | zero =>
      have hp := (scaled_point hρ hz hz' (r := t) (by rw [norm_real]; exact ht.le)).1
      rw [iteratedDeriv_zero]
      change UniqueCFT.Modular.Inclusion.smooth K n t (S.clock.act (Complex.exp (-(t:ℂ)) * z) x) = _
      rw [smooth_real, ← motion_low_apply]
      congr 1
      refine (S.scale_act (V := (motion K t).toContinuousLinearMap) (r := t)
        (fun x => (motion K t).norm_map x) (fun s x => S.scale_future h.future t s x)
        (by linarith) x).trans ?_
      rw [← mul_assoc, ofReal_exp, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rfl
    | succ m ih =>
      have ha : AnalyticAt ℂ (g n) t := by
        have hu : IsOpen (Metric.ball (0:ℂ) r₀) := Metric.isOpen_ball
        refine DifferentiableOn.analyticAt (s := Metric.ball 0 r₀) (fun w hw =>
          (hg n w (le_of_lt (by simpa using hw))).differentiableWithinAt) (hu.mem_nhds ?_)
        simpa using ht
      have hi := (ha.iterated_deriv m).differentiableAt.hasDerivAt
      rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_succ] at hi
      have h₁ := HasDerivAt.scomp (h := fun u : ℝ => (u:ℂ)) t hi ofRealCLM.hasDerivAt
      have h₂ := (((low K n).comp (S.clock.act z)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        (h.iterate_derivative S hx m t)
      have he : (fun u : ℝ => iteratedDeriv m (g n) (u:ℂ)) =ᶠ[𝓝 t] fun u =>
          low K n (S.clock.act z (motion K u ((velocity (flow h.future))^[m] x))) := by
        have ho : IsOpen {u : ℝ | |u| < r₀} := isOpen_lt continuous_abs continuous_const
        filter_upwards [ho.mem_nhds ht] with u hu
        exact ih u hu
      have h₃ := (h₁.congr_of_eventuallyEq he.symm).unique h₂
      simpa only [ofRealCLM_apply, ofReal_one, one_smul] using! h₃
  refine le_of_tendsto' (low_tendsto K _).norm fun n => ?_
  have h₀ := hd n m 0 (by simpa using hr₀)
  rw [motion_zero, ofReal_zero] at h₀
  rw [← h₀]
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr₀
    (DifferentiableOn.diffContOnCl fun w hw => ?_) (fun w hw => hb n w ?_)).trans_eq ?_
  · rw [closure_ball _ hr₀.ne'] at hw
    exact (hg n w (by simpa using hw)).differentiableWithinAt
  · exact (mem_sphere_zero_iff_norm.mp hw).le
  · unfold r₀
    rw [div_eq_mul_inv, ← inv_pow, inv_div]
    ring

end Speed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
