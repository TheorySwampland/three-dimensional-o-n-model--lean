module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Tilt

/-! Bounds on the coordinates recorded in addition to a given set.
For at most two extra coordinates, the exponential of their absolute
sum is dominated by a sum of at most four one-coordinate tilts and one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T : Type} [DecidableEq T] {S R : Finset T}

def added (S R : Finset T) : Finset R := univ.filter fun i => (i:T) ∉ S

theorem mem_added {i : R} : i ∈ added S R ↔ (i:T) ∉ S := by simp [added]

theorem card_added_le (S R : Finset T) : (added S R).card ≤ (R \ S).card := by
  refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
  intro i hi
  exact mem_sdiff.mpr ⟨i.property, mem_added.mp hi⟩

theorem extra_eq (S R : Finset T) (x : R → ℝ) :
    extra S R x = ∑ i ∈ added S R, |x i| := by
  simp [extra, added, sum_filter]

theorem continuous_extra (S R : Finset T) : Continuous (extra S R) := by
  simp_rw [show extra S R = fun x => ∑ i ∈ added S R, |x i| from funext (extra_eq S R)]
  fun_prop

def twoSigns (a z : ℝ) : ℝ := Real.exp (a*z) + Real.exp (-a*z)

theorem twoSigns_nonneg (a z : ℝ) : 0 ≤ twoSigns a z := by
  unfold twoSigns
  positivity

theorem exp_abs_le (a z : ℝ) : Real.exp (a*|z|) ≤ twoSigns a z := by
  unfold twoSigns
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (by positivity)

theorem exp_extra_le (C : ℝ) (h : (R \ S).card ≤ 2) (x : R → ℝ) :
    Real.exp (C * extra S R x) ≤ 1 + ∑ i ∈ added S R, twoSigns (2 * |C|) (x i) := by
  rw [extra_eq]
  rcases (added S R).eq_empty_or_nonempty with he | he
  · simp [he]
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ (fun i => |x i|) he
  have hn : ((added S R).card : ℝ) ≤ 2 := by exact_mod_cast (card_added_le S R).trans h
  have bound : (∑ j ∈ added S R, |x j|) ≤ 2 * |x i| := by
    refine (sum_le_card_nsmul _ _ _ hmax).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
  have hle : C * ∑ j ∈ added S R, |x j| ≤ (2*|C|)*|x i| := by
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul (le_abs_self C) bound (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  refine (Real.exp_le_exp.mpr hle).trans ((exp_abs_le _ _).trans ?_)
  exact (single_le_sum (f := fun j => twoSigns (2 * |C|) (x j))
      (fun _ _ => twoSigns_nonneg _ _) hi).trans (le_add_of_nonneg_left one_pos.le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
