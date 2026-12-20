module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Ring

/-! Total variation of a finite record law, in the event convention of
ising-ii/random.md, lines 28–32 and 114. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {I : Type} [Fintype I]

theorem discrete_tv (p q : I → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    (∑ i, max (p i - q i) 0) = (1/2 : ℝ) * ∑ i, |p i - q i| := by
  have h (x : ℝ) : max x 0 = (1/2 : ℝ) * (x + |x|) := by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, abs_of_nonpos hx]
      ring
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp, hq, sub_self, zero_add]

theorem variation_event (p q : I → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    (∑ i, max (p i - q i) 0) = ⨆ S : Finset I, |(∑ i ∈ S, p i) - (∑ i ∈ S, q i)| := by
  classical
  apply le_antisymm
  · let S := Finset.univ.filter fun i => 0 < p i - q i
    refine Finite.le_ciSup_of_le S (le_trans ?_ (le_abs_self _))
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · exact max_le le_rfl hi.le
    · exact max_le (le_of_not_gt hi) le_rfl
  · have h (p q : I → ℝ) (S : Finset I) :
        (∑ i ∈ S, p i) - (∑ i ∈ S, q i) ≤ ∑ i, max (p i - q i) 0 := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.sum_le_sum fun i _ => le_max_left (p i - q i) 0).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_right _ _)
    refine ciSup_le fun S => abs_sub_le_iff.mpr ⟨h p q S, ?_⟩
    refine (h q p S).trans_eq ?_
    rw [discrete_tv q p hq hp, discrete_tv p q hp hq]
    simp_rw [abs_sub_comm (q _) (p _)]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
