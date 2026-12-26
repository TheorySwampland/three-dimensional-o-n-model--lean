module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.Pick
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring

/-! A sign condition on the logarithmic derivative rules out roots
in the upper half-plane. Approach a putative root from below, cancelling
the common power so the argument also applies at multiple roots. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Polynomial Filter
open scoped Topology ComplexConjugate

private theorem factor (m : ℕ) (t : ℝ) (a u v : ℂ) :
    (((m : ℂ) * a * u + a * (-(t : ℂ) * Complex.I) * v) *
      conj (a * (-(t : ℂ) * Complex.I) * u)).im =
      Complex.normSq a * t * ((m : ℝ) * Complex.normSq u + t * (v * conj u).im) := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem no_upper {p : ℂ[X]} (hp : p ≠ 0)
    (h : ∀ z : ℂ, 0 < z.im → ((derivative p).eval z * conj (p.eval z)).im ≤ 0)
    (z : ℂ) (hz : 0 < z.im) : p.eval z ≠ 0 := by
  intro he
  have hm := (rootMultiplicity_pos hp).mpr (show p.IsRoot z from he)
  obtain ⟨q,hq,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp z
  have hq0 : q.eval z ≠ 0 := fun e => hn (dvd_iff_isRoot.mpr e)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hk] at hq
  let w (t : ℝ) := z + -(t : ℂ) * Complex.I
  let F (t : ℝ) := ((k+1 : ℕ) : ℝ) * Complex.normSq (q.eval (w t)) +
    t * ((derivative q).eval (w t) * conj (q.eval (w t))).im
  have hw : Continuous w :=
    continuous_const.add (Complex.continuous_ofReal.neg.mul continuous_const)
  have hc : Continuous F :=
    (continuous_const.mul (Complex.continuous_normSq.comp (q.continuous.comp hw))).add
      (continuous_id.mul (Complex.continuous_im.comp (((derivative q).continuous.comp hw).mul
        (Complex.continuous_conj.comp (q.continuous.comp hw)))))
  have h0 : 0 < F 0 := by
    simp only [F, w, Complex.ofReal_zero, neg_zero, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Complex.normSq_pos.mpr hq0)
  refine h0.not_ge (le_of_tendsto ((hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds] with t ht htz
  have ht' : 0 < t := ht
  have hs := h (w t) (by simpa [w] using sub_pos.mpr htz)
  have hd : w t - z = -(t : ℂ) * Complex.I := add_sub_cancel_left _ _
  rw [hq, derivative_mul, derivative_X_sub_C_pow, Nat.succ_sub_one] at hs
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hd, pow_succ] at hs
  rw [factor] at hs
  have hne : -(t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht'.ne')) Complex.I_ne_zero
  exact nonpos_of_mul_nonpos_right hs
    (mul_pos (Complex.normSq_pos.mpr (pow_ne_zero _ hne)) ht')

theorem splits_of_sign {p : ℝ[X]}
    (h : ∀ z : ℂ, 0 < z.im → (aeval z (derivative p) * conj (aeval z p)).im ≤ 0) :
    p.Splits := by
  by_cases hp : p = 0
  · exact hp ▸ Splits.zero
  apply StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.splits_of_upper
  intro z hz
  rw [← eval_map_algebraMap]
  refine no_upper (map_ne_zero hp) ?_ z hz
  intro w hw
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap]
  exact h w hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
