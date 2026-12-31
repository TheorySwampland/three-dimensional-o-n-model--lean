module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Envelope

/-! Uniform moments of the signed synchronous window in a mixed pair
of free laws. No separation or distinctness of the two sites is needed.
Only the slots indexing ordered pairs have to be distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

variable {β : ℝ} {μ : Law} {Λ : Finset Site} {I J : Type} [Fintype I] [Fintype J]
  {x : I → Site} {u : I → ℝ} {p : J → I × I} {q : J → XY.Charge Site} {a : J → ℝ}

namespace Wick

theorem power_bound (hβ : 0 ≤ β) (hμ : μ = XY.freeLaw β Λ ∨ μ = XY.freeState β)
    (hx : ∀ i, x i ∈ Λ) (hu : ∀ i, 0 ≤ u i) (hp : Function.Injective p)
    (hq : ∀ j, q j = edge x (p j)) (ha : ∀ j, |a j| ≤ u (p j).1 * u (p j).2)
    (b : Bool) (n : ℕ) {r : XY.Charge Site} (hr : Inside Λ r) :
    |mixed μ (XY.freeState β) (joint b r * window b q a ^ n)| ≤ envelope β x u n r := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero,mul_one,envelope_zero]
    exact hr.mixed_le hβ hμ b
  | succ n ih =>
    rw [pow_succ',← mul_assoc,window,Finset.mul_sum,Finset.sum_mul,map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => ?_).trans (both x u hu n r hp ha))
    have hi : Inside Λ (q j) := by
      rw [hq]
      exact (inside_site (hx _)).div (inside_site (hx _))
    rw [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,abs_mul,← hq j]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [joint_mul,smul_mul_assoc,add_mul,map_smul,map_add,smul_eq_mul,one_div,
      inv_mul_eq_div,abs_div,abs_of_pos (zero_lt_two' ℝ)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (ih (hr.mul hi)) (ih (hr.div hi)))) zero_le_two

end Wick

/-- The same bound holds for either half-angle, all real weights,
and for both choices of the first replica. -/
theorem window_moment (hβ : 0 ≤ β) (hμ : μ = XY.freeLaw β Λ ∨ μ = XY.freeState β)
    (hx : ∀ i, x i ∈ Λ) (hu : ∀ i, 0 ≤ u i) (hp : Function.Injective p)
    (hq : ∀ j, q j = XY.evaluation (x (p j).1) / XY.evaluation (x (p j).2))
    (ha : ∀ j, |a j| ≤ u (p j).1 * u (p j).2) (b : Bool) (n : ℕ) :
    |mixed μ (XY.freeState β) (Wick.window b q a ^ n)| ≤
      (n.factorial : ℝ)^2 * bubble β x u ^ n := by
  have h := Wick.power_bound hβ hμ hx hu hp hq ha b n (Wick.inside_one Λ)
  rw [Wick.joint_one,one_mul,Wick.envelope_one] at h
  exact h.trans (Wick.bound x u hβ hu n)

theorem window_even (hβ : 0 ≤ β) (hμ : μ = XY.freeLaw β Λ ∨ μ = XY.freeState β)
    (hx : ∀ i, x i ∈ Λ) (hu : ∀ i, 0 ≤ u i) (hp : Function.Injective p)
    (hq : ∀ j, q j = XY.evaluation (x (p j).1) / XY.evaluation (x (p j).2))
    (ha : ∀ j, |a j| ≤ u (p j).1 * u (p j).2) (b : Bool) (n : ℕ) (hn : Even n) :
    (∫ z, |Wick.window b q a (XY.points Site z.1, XY.points Site z.2)|^n
      ∂μ.toMeasure.prod (XY.freeState β).toMeasure) ≤
      (n.factorial : ℝ)^2 * bubble β x u ^ n := by
  have h := (le_abs_self _).trans (window_moment hβ hμ hx hu hp hq ha b n)
  simpa only [mixed_apply,ContinuousMap.pow_apply,hn.pow_abs] using h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous
end
