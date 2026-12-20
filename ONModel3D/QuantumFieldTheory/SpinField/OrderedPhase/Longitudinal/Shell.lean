module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Summation of the first and second powers of the three-dimensional
inverse-distance weight. On each successive shell the extra power
cancels the linear growth of the first-power sum. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open StatisticalMechanics.PhaseDiagram
open Critical
  (mem_box_norm sub_mem_double_box contactWeight contactWeight_nonneg
    contactWeight_le_one contactWeight_shell contactWeight_sum)

private theorem contactWeight_sq_shell (r : ℕ) :
    ∑ x ∈ box (r+1) \ box r, (contactWeight x)^2 ≤ 26 := by
  have h (x : Site) (hx : x ∈ box (r+1) \ box r) :
      (contactWeight x)^2 ≤ contactWeight x * (1 + (r : ℝ))⁻¹ := by
    have ht := lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hx).2)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (add_le_add_right ht.le _))
      (contactWeight_nonneg x)
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),add_comm 1]
  exact contactWeight_shell r

theorem contactWeight_sq_box (r : ℕ) :
    ∑ x ∈ box r, (contactWeight x)^2 ≤ 26 * (r+1 : ℝ) := by
  induction r with
  | zero =>
    refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun x _ =>
      pow_le_one₀ (contactWeight_nonneg x) (contactWeight_le_one x)).trans ?_
    norm_num [Pressure.box_card]
  | succ r ih =>
    rw [← Finset.sum_sdiff (Pressure.box_succ r)]
    refine (add_le_add (contactWeight_sq_shell r) ih).trans_eq ?_
    push_cast
    ring

theorem contactWeight_sq_row {r : ℕ} {x : Site} (hx : x ∈ box r) :
    ∑ y ∈ box r, (contactWeight (x-y))^2 ≤ 26 * (2*r+1 : ℝ) := by
  have hi : Set.InjOn (fun y => x-y) (box r : Set Site) :=
    fun _ _ _ _ h => sub_right_injective h
  have hs : (box r).image (fun y => x-y) ⊆ box (2*r) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact sub_mem_double_box hx hy
  rw [← Finset.sum_image (f := fun z => (contactWeight z)^2) hi]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using contactWeight_sq_box (2*r)

theorem contactWeight_sq_sum (r : ℕ) :
    ∑ x ∈ box r, ∑ y ∈ box r, (contactWeight (x-y))^2 ≤ 26 * (2*r+1 : ℝ)^4 := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun _ hx => contactWeight_sq_row hx).trans_eq ?_
  rw [nsmul_eq_mul,Pressure.box_card]
  push_cast
  ring

private theorem box_factor_bound {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    26 * (2*r+1 : ℝ)^k ≤ (26 * 3^k) * (r : ℝ)^k := by
  have ht : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k)
    (by norm_num)

theorem exists_box_decay_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      (∑ x ∈ box R, ∑ y ∈ box R, 1 / (1 + dist x y)) ≤ C * (R : ℝ)^5 := by
  refine ⟨26 * 3^5,by positivity,fun R hR => ?_⟩
  simpa only [contactWeight,dist_eq_norm,one_div] using
    (contactWeight_sum R).trans (box_factor_bound hR 5)

theorem exists_box_decay_sq_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      (∑ x ∈ box R, ∑ y ∈ box R, 1 / (1 + dist x y)^2) ≤ C * (R : ℝ)^4 := by
  refine ⟨26 * 3^4,by positivity,fun R hR => ?_⟩
  simpa only [contactWeight,dist_eq_norm,one_div,inv_pow] using
    (contactWeight_sq_sum R).trans (box_factor_bound hR 4)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
