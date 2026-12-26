module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Likelihood
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Projection
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Result
import Mathlib.Tactic

/-! The same absolute constant pays for the two endpoint weights, even at a
repeated endpoint, and for the change of Gaussian likelihood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {B G D F : Ω → ℝ} {d : T → Ω → ℝ} {C L p h t : ℝ}

open Finset
variable [DecidableEq T]

def factor := Real.exp 7 * (1 + 4 * tiltMax (2*|(7:ℝ)|))

theorem factor_pos : 0 < factor := by
  unfold factor
  have := tiltMax_pos (2*|(7:ℝ)|)
  positivity

def mark (i j : R) (x : R → ℝ) := Real.exp (2 * |x i| + 2 * |x j|)

omit [MeasurableSpace Ω] [DecidableEq T] in
theorem mark_pos (i j : R) (x : R → ℝ) : 0 < mark i j x := Real.exp_pos _

theorem extra_ge (S : Finset T) (x : R → ℝ) (i : R) (hi : (i:T) ∉ S) :
    |x i| ≤ extra S R x := by
  rw [extra_eq]
  exact single_le_sum (fun j _ => abs_nonneg (x j)) (mem_added.mpr hi)

theorem extra_nonneg (S : Finset T) (x : R → ℝ) : 0 ≤ extra S R x := by
  rw [extra_eq]
  exact sum_nonneg (fun _ _ => abs_nonneg _)

theorem mark_le (i j : R) (hi : (i:T) ∉ S) (hj : (j:T) ∉ S) (x : R → ℝ) :
    mark i j x * Real.exp (extra S R x + 1)^3 ≤ Real.exp (7*(1+extra S R x)) := by
  rw [mark, ← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  norm_num
  linarith only [extra_ge S x i hi, extra_ge S x j hj]

theorem erase_two (R : Finset T) (i j : R) :
    ∃ S : Finset T, S ⊆ R ∧ (R \ S).card ≤ 2 ∧ (i:T) ∉ S ∧ (j:T) ∉ S := by
  refine ⟨R \ {i.val,j.val}, sdiff_subset, ?_, by simp, by simp⟩
  have ha : R \ (R \ {i.val,j.val}) ⊆ {i.val,j.val} := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    by_contra he
    exact hx' (mem_sdiff.mpr ⟨hx,he⟩)
  exact (card_le_card ha).trans ((card_insert_le _ _).trans (by simp))

omit [MeasurableSpace Ω] in
theorem mark_test (hu : ∀ σ k, |Y σ k| ≤ 1) (i j : R) : Test R Y factor (mark i j) := by
  obtain ⟨S,h,hc,hi,hj⟩ := erase_two R i j
  let f (x : R → ℝ) := Real.exp (7*(1+extra S R x))
  have hh (σ : Ω) := extend_offset 7 1 h hc (hu σ) (f := fun _ => 1)
    (fun _ => zero_le_one) (by simpa only [mul_one] using integrable_phi S (Y σ))
  simp only [mul_one,integral_phi] at hh
  have hf : Test R Y factor f := by
    have hm : Continuous f := (continuous_const.mul
      (continuous_const.add (continuous_extra _ _))).rexp
    exact ⟨hm.measurable,fun _ => (Real.exp_pos _).le,fun σ => (hh σ).1,fun σ => (hh σ).2⟩
  refine hf.of_le (by unfold mark; fun_prop) (fun x => (mark_pos i j x).le) ?_
  intro x
  refine le_trans ?_ (mark_le i j hi hj x)
  exact le_mul_of_one_le_right (mark_pos _ _ _).le
    (one_le_pow₀ (Real.one_le_exp_iff.mpr (add_nonneg (extra_nonneg _ _) zero_le_one)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
