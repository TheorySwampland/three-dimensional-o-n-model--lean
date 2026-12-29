module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Phase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-! Uniform estimates on the inner parameter strip at every power of the frequency. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Squeeze.Box

variable {δ L a : ℝ} {F : Row}

private theorem mass (h : Box δ L F) :
    ∃ C > (0:ℝ), ∀ a, |a| ≤ δ/2 → ∫ x, ‖F (a,x)‖ ≤ C := by
  have hd := h.width
  have hl := h.size
  let K := Icc (-L) L
  have hh : IsCompact K := isCompact_Icc
  have hc : ContinuousOn F (Icc (-(δ/2)) (δ/2) ×ˢ K) :=
    fun z hz => (h.regular z ((abs_le.mpr hz.1).trans_lt (half_lt_self hd))).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hh).exists_bound_of_continuousOn hc
  refine ⟨(2*L)*(|B|+1), by positivity,fun a ha => ?_⟩
  have hu := ha.trans_lt (half_lt_self hd)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun x => ‖F (a,x)‖)
    (fun x hx => by rw [h.away (a,x) hu (lt_of_not_ge (fun hx' => hx (abs_le.mp hx'))),norm_zero])]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := |B|+1)
    (hh.measure_lt_top (μ := volume)) (fun x hx => ?_)).trans ?_
  · rw [norm_norm]
    exact (hB (a,x) ⟨abs_le.mp ha,hx⟩).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))
  · dsimp only [K]
    rw [Real.volume_real_Icc_of_le (neg_le_self h.size.le)]
    exact le_of_eq (by ring)

private theorem shift (h : Box δ L F) (k : ℕ) (ha : |a| < δ) (y : ℝ) :
    ‖y‖^k * ‖transform (fun x => F (a,x)) y‖ =
      ‖transform (fun x => (space^[k] F) (a,x)) y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : Box δ L (space^[k] F) := by
      clear ih
      induction k with
      | zero => exact h
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.spatial
    have he : deriv (fun x => (space^[k] F) (a,x)) = (fun x => space (space^[k] F) (a,x)) :=
      funext fun x => (hs.second ha x).deriv
    rw [pow_succ',mul_assoc,ih,Function.iterate_succ_apply',← he]
    exact (transform_step ((hs.smooth ha).differentiable (by simp))
      (hs.integrable ha) (by rw [he]; exact hs.spatial.integrable ha) _).symm

theorem bound (h : Box δ L F) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ a, |a| ≤ δ/2 → ∀ s : ℝ,
      ‖price F (a,s)‖ ≤ C / (1+Real.exp s)^k := by
  have hh : Box δ L (space^[k] F) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.spatial
  obtain ⟨A,ha,hA⟩ := h.mass
  obtain ⟨B,hb,hB⟩ := hh.mass
  refine ⟨2^k * max A B, by positivity,fun a hu s => ?_⟩
  let y := Real.exp s
  have hy : 0 < y := Real.exp_pos _
  change ‖transform (fun x => F (a,x)) y‖ ≤ _ / (1+y)^k
  rw [le_div_iff₀ (by positivity), mul_comm]
  by_cases hx : y ≤ 1
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (show 1+y ≤ 2 by linarith) k)
      ((Tail.basic _ _).trans ((hA a hu).trans (le_max_left ..))) (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 1+y ≤ 2*y by linarith) k) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc,show y^k = ‖y‖^k by rw [Real.norm_of_nonneg hy.le],
    h.shift k (hu.trans_lt (half_lt_self h.width))]
  exact mul_le_mul_of_nonneg_left ((Tail.basic _ _).trans
    ((hB a hu).trans (le_max_right ..))) (by positivity)

end Squeeze.Box

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
