module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Profile.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity

/-! # Differentiating along the shape and the logarithmic scale -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

variable {k : ℕ} {C δ a s u : ℝ}

open Filter
open scoped Topology

theorem profile_deriv (hq : 0 < q) (hk : q < 2*(k:ℝ)) (F G H : ℝ → ℝ → ℂ)
    (_hδ : 0 < δ) (hC : 0 < C)
    (h : ∀ a : ℝ, |a| < δ → ∀ s : ℝ,
      ContinuousAt (Function.uncurry F) (a,s) ∧ ContinuousAt (Function.uncurry G) (a,s) ∧
      ContinuousAt (Function.uncurry H) (a,s) ∧ ‖F a s‖ ≤ C/(1+Real.exp s)^k ∧
      ‖G a s‖ ≤ C/(1+Real.exp s)^k ∧ ‖H a s‖ ≤ C/(1+Real.exp s)^k ∧
      ∀ {A S : ℝ → ℝ} {α σ t : ℝ}, A t = a → S t = s → HasDerivAt A α t → HasDerivAt S σ t →
        HasDerivAt (fun r => F (A r) (S r)) (α • G a s + σ • H a s) t)
    {A S : ℝ → ℝ} (ha : ContDiff ℝ 1 A) (hs : ContDiff ℝ 1 S) (hu : |A u| < δ) :
    HasDerivAt (fun r => profile q F (A r) (S r))
      ((q * deriv S u / 2) • profile q F (A u) (S u) +
       (deriv A u • profile q G (A u) (S u) + deriv S u • profile q H (A u) (S u))) u := by
  let T (t x : ℝ) := F (A t) (S t+x)
  let V (t x : ℝ) := deriv A t • G (A t) (S t+x) + deriv S t • H (A t) (S t+x)
  let B := C * Real.exp (|S u|+1)^k
  let D := 1+‖deriv A u‖ + ‖deriv S u‖
  have hb : 0 < B := by unfold B; positivity
  have hd : 1 ≤ D := by unfold D; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  have hm : ∀ᶠ t in 𝓝 u, |A t| < δ ∧ |S t-S u| < 1 ∧
      ‖deriv A t‖ + ‖deriv S t‖ < D := by
    refine (ha.continuous.continuousAt.abs.eventually (gt_mem_nhds hu)).and ?_
    exact ((hs.continuous.continuousAt.sub_const (S u)).abs.eventually
      (gt_mem_nhds (by simp))).and (((ha.continuous_deriv le_rfl).norm.add
        (hs.continuous_deriv le_rfl).norm).continuousAt.eventually
          (gt_mem_nhds (by unfold D; simp only [add_assoc]; exact lt_add_of_pos_left _ one_pos)))
  obtain ⟨r,hr,hm⟩ := Metric.eventually_nhds_iff.mp hm

  have ht := (ha.differentiable (by simp))
  have hw := (hs.differentiable (by simp))
  have hf : ∀ t, |t-u| < r → Continuous (T t) ∧ Continuous (V t) ∧ ∀ x,
      ‖T t x‖ ≤ D*B/(1+Real.exp x)^k ∧ ‖V t x‖ ≤ D*B/(1+Real.exp x)^k ∧
      HasDerivAt (fun z => T z x) (V t x) t := by
    intro t htu
    obtain ⟨ht₁,ht₂,ht₃⟩ := hm (show dist t u < r by rwa [Real.dist_eq])
    have hc (v : ℝ) : ContinuousAt (fun y => (A t,S t+y)) v := by fun_prop
    refine ⟨continuous_iff_continuousAt.mpr (fun v =>
      (h _ ht₁ (S t+v)).1.comp (f := fun y => (A t,S t+y)) (hc v)),?_,?_⟩
    · exact continuous_iff_continuousAt.mpr fun v =>
        ((h _ ht₁ (S t+v)).2.1.comp (f := fun y => (A t,S t+y)) (hc v)).const_smul (deriv A t) |>.add
          (((h _ ht₁ (S t+v)).2.2.1.comp (f := fun y => (A t,S t+y)) (hc v)).const_smul (deriv S t))
    intro x
    have hh (z : ℝ) := (h _ ht₁ z).2.2.2
    have he := shifted_bound k hC.le ht₂ (fun z => (hh z).1) x
    have hg := shifted_bound k hC.le ht₂ (fun z => (hh z).2.1) x
    have hi := shifted_bound k hC.le ht₂ (fun z => (hh z).2.2.1) x
    refine ⟨he.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hb.le hd)
      (by positivity)),?_,(hh _).2.2.2 rfl rfl (ht t).hasDerivAt ((hw t).hasDerivAt.add_const x)⟩
    unfold V
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hi (norm_nonneg _))).trans ?_
    rw [← add_mul,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht₃.le hb.le) (by positivity)

  have hl := spectral_deriv hq hk T V (D*B) (mul_nonneg (zero_le_one.trans hd) hb.le) u ⟨r,hr,hf⟩
  have hv : spectral q (V u) 0 =
      deriv A u • spectral q (G (A u)) (S u) + deriv S u • spectral q (H (A u)) (S u) := by
    have hc (t : ℝ) : ContinuousAt (fun y => (A u,y)) t := by fun_prop
    have hh (z : ℝ) := h _ hu z
    have hg := log_apply hq hk (G (A u))
      (continuous_iff_continuousAt.mpr (fun s => (hh s).2.1.comp (hc s)))
      (fun s => (hh s).2.2.2.2.1) (S u)
    have hi := log_apply hq hk (H (A u))
      (continuous_iff_continuousAt.mpr (fun s => (hh s).2.2.1.comp (hc s)))
      (fun s => (hh s).2.2.2.2.2.1) (S u)
    have hn := hf u (by simpa using hr)
    refine Lp.ext ?_
    filter_upwards [log_apply hq hk (V u) hn.2.1 (fun x => (hn.2.2 x).2.1) 0,
      Lp.coeFn_add (deriv A u • spectral q (G (A u)) (S u))
        (deriv S u • spectral q (H (A u)) (S u)),
      Lp.coeFn_smul (deriv A u) (spectral q (G (A u)) (S u)),
      Lp.coeFn_smul (deriv S u) (spectral q (H (A u)) (S u)),hg,hi] with x hx hx' h₁ h₂ h₃ h₄
    rw [hx,hx',Pi.add_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,h₃,h₄,zero_add]
  have he : (fun t => spectral q (T t) 0) =ᶠ[𝓝 u] fun t => spectral q (F (A t)) (S t) := by
    filter_upwards [Metric.ball_mem_nhds u hr] with t ht'
    have hw := (hm (show dist t u < r from ht')).1
    exact (shifted_eq hq hk (F (A t)) hC.le
      (continuous_iff_continuousAt.mpr (fun s => (h _ hw s).1.comp
        (show ContinuousAt (fun y => (A t,y)) s by fun_prop)))
      (fun s => (h _ hw s).2.2.2.1) (S t)).symm
  rw [hv] at hl
  have hh := (((hw u).hasDerivAt.const_mul q).div_const 2).exp
  refine (hh.smul (hl.congr_of_eventuallyEq he.symm)).congr_deriv ?_
  unfold profile
  rw [add_comm,smul_add,smul_comm (deriv A u),smul_comm (deriv S u),
    smul_smul (q*deriv S u/2),mul_comm (q*deriv S u/2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
