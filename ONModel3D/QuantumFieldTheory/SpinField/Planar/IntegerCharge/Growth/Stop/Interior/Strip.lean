module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior.Strip.Point
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Boundary.Scale

/-! The thin strip in large-charge/foldcharge.md (2). The whole strip
has order R l² sites. Away from the inner cube it suffices to charge
the weaker axial cost at l uniformly, since the target allows R √l. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior

open NonGaussian Bridge.Prediction Threshold Scaling.Endpoint

variable {ν : State} {R l : ℕ}

private theorem strip_mass (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hlR : l ≤ R) :
    (∑ y ∈ box R, ((if y ∈ box l then twoPoint ν y else 0) +
      (if transverse y ≤ l then Lower.axialFactor * prefixMaximum ν R / power l else 0))) ≤
        28 * (Lower.axialFactor * prefixMaximum ν R) * R * Real.sqrt (l : ℝ) := by
  have hr : 1 ≤ R := hl.trans hlR
  let A := Lower.axialFactor * prefixMaximum ν R
  have ha : 0 ≤ A := mul_nonneg Lower.axialFactor_pos.le (zero_le_one.trans (one_le_prefixMaximum hν hr))
  have hp : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hs : ∑ y ∈ box R, (if y ∈ box l then twoPoint ν y else 0) ≤ A * R * √(l:ℝ) := by
    rw [← Finset.sum_filter]
    have hbox := Finset.sum_le_sum_of_subset_of_nonneg
      (show ((box R).filter fun y => y ∈ box l) ⊆ box l from fun _ h => (Finset.mem_filter.mp h).2)
      (f := twoPoint ν) (fun y _ _ => twoPoint_nonneg hν y)
    refine hbox.trans ((boxSum_le_prefixMaximum ν hl hlR).trans ?_)
    rw [← power_eq hl,power,← mul_assoc]
    have hm : prefixMaximum ν R ≤ A :=
      le_mul_of_one_le_left (zero_le_one.trans (one_le_prefixMaximum hν hr)) Lower.axialFactor_ge_one
    exact mul_le_mul_of_nonneg_right (mul_le_mul hm (Nat.cast_le.mpr hlR) hp.le ha) (Real.sqrt_nonneg _)
  have ht : (∑ y ∈ box R, (if transverse y ≤ l then A / power l else 0)) ≤
      27 * A * R * √(l : ℝ) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (strip_card hr hl) (div_nonneg ha (power_pos hl).le)).trans_eq ?_
    rw [power]
    field_simp
    rw [Real.sq_sqrt hp.le,mul_comm]
  rw [Finset.sum_add_distrib]
  exact (add_le_add hs ht).trans_eq (by unfold A; ring)

/-- Small transverse distance contributes only to the first term in
the stopping estimate, for each of the six faces separately. -/
theorem strip (hν : IsFreeBoundaryState betaChi ν) : Strip ν := by
  have hF := Lower.axialFactor_pos
  refine ⟨2 * 8^2 * 28 * Lower.axialFactor^3, by positivity, ?_⟩
  intro R hR l hl hlR e
  have hr : 0 < R := by omega
  have hr' : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have hu := Lower.axial_bound hν hr hl (show l ≤ 64*R by omega)
  have hv := axial_away hν hr (show 1 ≤ R / 2 by omega) (by omega) (by omega)
  refine (Finset.sum_le_sum (s := box R) fun y hy => strip_point hν hu hv e hy).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (strip_mass hν hl (show l ≤ R by omega))
    (by positivity)).trans_eq ?_
  rw [← power_eq hr,power,Real.sqrt_div (Nat.cast_nonneg _)]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior
