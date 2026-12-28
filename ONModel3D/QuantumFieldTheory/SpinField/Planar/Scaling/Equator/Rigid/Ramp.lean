module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A jump of length v contributes the average of L' against a
triangle of mass v²/2. Integrating the triangle once gives an oriented
interval integral. It works with both signs of v, including at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Filter MeasureTheory Set
open scoped Topology

def ramp (L : ℝ → ℝ) (s v : ℝ) : ℝ := ∫ u in (0 : ℝ)..v, L (s + u) - L s

def jump (L : ℝ → ℝ) (s v : ℝ) : ℝ := L (s + v) - L s - v * deriv L s

/-- Regularity of the logarithm of the mass read at log radius s. -/
structure Regular (L : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ L
  range : ∀ s, deriv L s ∈ Icc (0 : ℝ) 2
  smooth : ∃ B : ℝ, 0 ≤ B ∧ ∀ s v, |deriv L (s + v) - deriv L s| ≤ B * |v|

variable {L : ℝ → ℝ} {B : ℝ}

theorem ramp_nonneg (hm : Monotone L) (s v : ℝ) : 0 ≤ ramp L s v := by
  unfold ramp
  rcases le_total 0 v with hv | hv
  · exact intervalIntegral.integral_nonneg hv fun _ hu =>
      sub_nonneg.mpr (hm (le_add_of_nonneg_right hu.1))
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hv fun _ hu =>
      neg_nonneg.mpr (sub_nonpos.mpr (hm (add_le_of_nonpos_right hu.2)))

theorem ramp_affine (a b s v : ℝ) :
    ramp (fun x => b + a * x) s v = a * (v ^ 2 / 2) := by
  simp only [ramp, mul_add, ← add_assoc, add_sub_cancel_left]
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

theorem Regular.ramp_mem (h : Regular L) (s v : ℝ) :
    ramp L s v ∈ Icc 0 (v ^ 2) := by
  have hn := monotone_of_deriv_nonneg h.diff (fun x => (h.range x).1)
  refine ⟨ramp_nonneg hn s v, ?_⟩
  have hm : Monotone (fun x => 2 * x - L x) := by
    have hd (x : ℝ) : HasDerivAt (fun y => 2 * y - L y) (2 - deriv L x) x := by
      simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul 2).sub (h.diff x).hasDerivAt
    exact monotone_of_hasDerivAt_nonneg hd (fun x => sub_nonneg.mpr (h.range x).2)
  have hc : Continuous (fun u => L (s + u) - L s) :=
    (h.diff.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  have he : ramp (fun x => 2 * x - L x) s v = v ^ 2 - ramp L s v := by
    unfold ramp
    simp_rw [show ∀ u, 2 * (s + u) - L (s + u) - (2 * s - L s) =
      2 * u - (L (s + u) - L s) from fun u => by ring]
    rw [intervalIntegral.integral_sub ((show Continuous (fun u : ℝ => 2 * u) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_id]
    ring
  exact sub_nonneg.mp (he ▸ ramp_nonneg hm s v)

theorem continuous_ramp (h : Continuous L) (s : ℝ) : Continuous (ramp L s) :=
  (intervalIntegral.differentiable_integral_of_continuous
    ((h.comp (continuous_const.add continuous_id)).sub continuous_const)).continuous

theorem continuous_jump (h : Continuous L) (s : ℝ) : Continuous (jump L s) := by
  unfold jump
  fun_prop

theorem ramp_deriv (h : Differentiable ℝ L) (s v : ℝ) :
    HasDerivAt (fun t => ramp L t v) (jump L s v) s := by
  let F := fun r => ∫ x in (0 : ℝ)..r, L x
  have hd (t : ℝ) : HasDerivAt F (L t) t :=
    intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable _ _)
      h.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuous.continuousAt
  have he (t : ℝ) : ramp L t v = F (t + v) - F t - v * L t := by
    unfold ramp F
    have hc : Continuous (fun u => L (t + u)) := by have := h.continuous; fun_prop
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_comp_add_left, add_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, intervalIntegral.integral_interval_sub_left
        (h.continuous.intervalIntegrable _ _) (h.continuous.intervalIntegrable _ _)]
  simp_rw [he]
  have hd' := (hd (s + v)).comp s ((hasDerivAt_id' s).add_const v)
  simpa only [Function.comp_def, mul_one, jump] using!
    (hd'.sub (hd s)).sub ((h s).hasDerivAt.const_mul v)

theorem jump_bound (h : Differentiable ℝ L) (hB : 0 ≤ B)
    (hb : ∀ s v, |deriv L (s + v) - deriv L s| ≤ B * |v|) (s v : ℝ) :
    |jump L s v| ≤ B * v ^ 2 := by
  let G := fun u => L (s + u * v)
  have hc : Continuous G := by unfold G; have := h.continuous; fun_prop
  have hd (u : ℝ) : HasDerivAt G (deriv L (s + u * v) * v) u := by
    simpa only [one_mul, G, Function.comp_def] using
      (h (s + u * v)).hasDerivAt.comp u (((hasDerivAt_id' u).mul_const v).const_add s)
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope G _ zero_lt_one hc.continuousOn
    fun u _ => hd u
  simp only [G, one_mul, zero_mul, add_zero, sub_zero, div_one] at he
  have hh := (hb s (u * v)).trans (mul_le_mul_of_nonneg_left
    (show |u * v| ≤ |v| by
      rw [abs_mul, abs_of_pos hu.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hu.2.le) hB)
  rw [jump, ← he, mul_comm v, ← sub_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq
    (by rw [mul_assoc, ← sq, sq_abs])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
