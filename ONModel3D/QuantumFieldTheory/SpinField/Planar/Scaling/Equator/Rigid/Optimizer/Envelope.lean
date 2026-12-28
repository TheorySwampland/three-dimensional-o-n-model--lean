module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Envelope
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform modulus estimates with a matched derivative price.
The logarithmic floor and the two real polynomial approximants may
depend on the fixed angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Set Filter Polynomial Complex
open Half (remainder remainder_eq)
open scoped Real Topology ComplexConjugate

def basePart (b : ℝ) (p : ℝ[X]) (u : ℝ) := b * u + u ^ 2 * p.eval u

def arcPart (b : ℝ) (p q : ℝ[X]) (r : ℝ) := (model 0 b p q (conj (rim r))).re

theorem arcPart_eq (b : ℝ) (p : ℝ[X]) {k q : ℝ[X]} (h : Represents k q)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    arcPart b p q r = arcTrace 0 b p r - height r * k.eval r := by
  rw [arcPart, model, aeval_conj, aeval_conj, ← map_pow, ← map_mul, arcTrace, source]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, conj_re, conj_im, I_re, I_im, zero_mul,
    one_mul, rim_re, sub_zero]
  linarith only [h.2 r hr]

private theorem exp_bound {u v w η : ℝ} (hu : u ≤ v) (hv : 0 < v)
    (hw : Real.log v + 2*w ≤ η) :
    u * Real.exp (2*w) ≤ Real.exp η := by
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  simpa only [Real.exp_add, Real.exp_log hv] using Real.exp_le_exp.mpr hw

/-- The multiplicative loss on the diameter vanishes quadratically
at the origin. The derivative price is the fixed-angle log bias. -/
theorem envelope {F : ℝ → ℝ} (h : Density F) (h₂ : ContDiff ℝ 2 F) (s : ℝ)
    {c ε : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) :
    ∃ (b : ℝ) (p q : ℝ[X]), q.coeff 0 = 0 ∧ π / 2 * q.coeff 1 ≤ bias F s c + ε ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, diameterNorm F s c u * Real.exp (2 * basePart b p u) ≤
        Real.exp (6 * ε * u ^ 2)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, arcNorm F s c r * Real.exp (2 * arcPart b p q r) ≤ Real.exp (12 * ε) := by
  obtain ⟨δ, hd, ht⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    ((totalCost_limit h h₂ s hc).eventually_lt_const (lt_add_of_pos_right _ he))).exists
  obtain ⟨p, q, k, hq, hl, hu, hb⟩ := (matched_log h h₂ s hc hd).weight he
  let b := -deriv (lowerLog F s c δ) 0 / 2
  refine ⟨b, p, q, hq.1, ?_, ?_, ?_⟩
  · rw [log_cost h h₂ s hc hd] at hb
    linarith only [ht, hb]
  · intro u hu'
    apply exp_bound (le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg u)))
      (lowerLog_pos F s c hd u)
    change lowerLog F s c δ u + 2 * basePart b p u ≤ 6 * ε * u^2
    have hv := mul_le_mul_of_nonneg_right (hl u hu').2 (sq_nonneg u)
    unfold basePart b
    linarith only [hv, lowerLog_split F s c δ u]
  intro r hr
  apply exp_bound (le_add_of_nonneg_right hd.le) (upperLog_pos F s c hd r)
  change upperLog F s c δ r + 2 * arcPart b p q r ≤ 12 * ε
  rw [arcPart_eq b p hq hr]
  unfold b
  linarith only [(hu r hr).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
