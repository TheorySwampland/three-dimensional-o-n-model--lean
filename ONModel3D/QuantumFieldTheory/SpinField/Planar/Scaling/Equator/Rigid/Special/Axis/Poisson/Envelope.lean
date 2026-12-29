module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Definition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform symbol estimates on errors outside expanding intervals. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {b : ℝ}

/-- The negative infinitesimal generator on densities. -/
def euler (f : ℝ → ℝ) (x : ℝ) : ℝ := - (f x + x * deriv f x)

structure Tail (f : ℕ → ℝ → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (f n)
  vanish : ∀ (n : ℕ) x, ‖x‖ < n+1 → f n x = 0
  decay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n x,
    ‖iteratedDeriv k (f n) x‖ * ‖x‖^(k+2) ≤ C

namespace Tail

variable {f : ℕ → ℝ → ℝ}

theorem absent (h : Tail f) (k n : ℕ) {x : ℝ} (hx : ‖x‖ < n+1) :
    iteratedDeriv k (f n) x = 0 := by
  have he : f n =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact h.vanish n y hy
  simpa using he.iteratedDeriv_eq k

theorem next (h : Tail f) : Tail (fun n => deriv (f n)) where
  smooth n := (contDiff_infty_iff_deriv.mp (h.smooth n)).2
  vanish n x hx := by simpa only [iteratedDeriv_one] using h.absent 1 n hx
  decay k := by
    obtain ⟨C,hc,hb⟩ := h.decay (k+1)
    refine ⟨C,hc,fun n x => ?_⟩
    rw [← iteratedDeriv_succ']
    by_cases hx : ‖x‖ < n+1
    · rw [h.absent _ _ hx, norm_zero,zero_mul]
      exact hc
    have ht : 1 ≤ ‖x‖ := le_trans (by simp) (not_lt.mp hx)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (show k+2 ≤ k+1+2 by omega))
      (norm_nonneg _)).trans (hb n x)

theorem smooth_iterate {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k g) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem eulerFormula {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (k : ℕ) :
    iteratedDeriv k (euler g) =
      fun x => - (((k:ℝ)+1)*iteratedDeriv k g x + x*iteratedDeriv (k+1) g x) := by
  induction k with
  | zero =>
    funext x
    simp [euler]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have hd (i : ℕ) : HasDerivAt (iteratedDeriv i g) (iteratedDeriv (i+1) g x) x := by
      rw [iteratedDeriv_succ]
      exact ((smooth_iterate h i).differentiable (by simp) x).hasDerivAt
    erw [(((hd k).const_mul ((k:ℝ)+1)).add ((hasDerivAt_id' x).mul (hd (k+1)))).neg.deriv]
    push_cast
    ring

theorem shift (h : Tail f) : Tail (fun n => euler (f n)) where
  smooth n := ((h.smooth n).add (contDiff_id.mul ((contDiff_infty_iff_deriv.mp (h.smooth n)).2))).neg
  vanish n x hx := by simp only [euler,h.vanish n x hx,h.next.vanish n x hx,mul_zero,add_zero,neg_zero]
  decay k := by
    obtain ⟨A,ha,hu⟩ := h.decay k
    obtain ⟨B,hb,hv⟩ := h.decay (k+1)
    refine ⟨((k:ℝ)+1)*A+B,by positivity,fun n x => ?_⟩
    rw [eulerFormula (h.smooth n), norm_neg]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ ‖x‖^(k+2))).trans ?_
    rw [add_mul,norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ k+1),mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left (hu n x) (by positivity)) ?_
    exact le_trans (le_of_eq (by ring)) (hv n x)

theorem rotate (h : Tail f) (j : ℕ) : Tail (fun n => euler^[j] (f n)) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.shift

end Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
