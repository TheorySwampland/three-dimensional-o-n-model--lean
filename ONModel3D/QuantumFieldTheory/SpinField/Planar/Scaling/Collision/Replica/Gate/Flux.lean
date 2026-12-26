module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Flux.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Weight

/-! The first connection from a chosen negative inner label can land
on an old positive label or a vertical vertex. The two contributions
are charged to the external count and the total vertical cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian.Bridge
open Collision.Group (total)
open Truncate (cutP)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
    {v : I → ℝ} {hv : 0 ≤ v} {R : Units I} {d : ℕ} {L r A B : ℝ}
    {p n s t x y : I → ℕ}

private theorem cut_le (h : Control g v 0 hv le_rfl R L 0)
    (hR : Room g v R d r A B p n s t x y) {j : I} (hj : y j ≠ 0) :
    cutP g v j (shift x (y - Pi.single j 1) (counted g v)) p n s t ≤
      mass g v * fee d L * r * (R.value p n s t * A ^ total x * B ^ (total y - 1)) := by
  let M := mass g v * (d.factorial : ℝ) * weight R p n s t x y j
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (mass_pos g v).le (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (R.value_nonneg ..) (Weight.prod_nonneg R.ha _))
      (Weight.prod_nonneg R.hb _))
  have hp : total p ≤ d := by
    have hd := hR.fits.pos
    rw [Group.total_add] at hd
    omega
  simp only [Truncate.cutP, shift]
  calc
    _ ≤ ∑ i, ((p i : ℝ) + R.rate v i) * (M * r) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_add, add_mul]
      refine add_le_add ?_ ?_
      · by_cases hi : p i = 0
        · simp [hi]
        have he := hR.edge i j (.inl hi) hj
        refine (mul_le_mul_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg _)
          (counted_nonneg g v hv _ _ _ _))).trans ?_
        exact (le_of_eq (by ac_rfl)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (plain_le h hR hj hi) hR.hr) (Nat.cast_nonneg _))
      · by_cases hi : v i = 0
        · simp [Units.rate, hi]
        have he := hR.edge i j (.inr hi) hj
        refine (mul_le_mul_of_nonneg_right he (mul_nonneg (hv i)
          (counted_nonneg g v hv _ _ _ _))).trans ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (active_le h hR hj hi) (hv i)) (mul_nonneg (R.ha i) hR.hr)).trans_eq ?_
        unfold Units.rate M
        ac_rfl
    _ = ((total p : ℝ) + ∑ i, R.rate v i) * (M * r) := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Nat.cast_sum]
      rfl
    _ ≤ ((d : ℝ) + L) * (M * r) := mul_le_mul_of_nonneg_right
      (add_le_add (Nat.cast_le.mpr hp) h.outer.total) (mul_nonneg hM hR.hr)
    _ = mass g v * fee d L * r * weight R p n s t x y j := by
      unfold fee M
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_le hR hj)
      (mul_nonneg (mul_nonneg (mass_pos g v).le (fee_nonneg d (h.outer.nonneg hv))) hR.hr)

/-- Without a negative inner label every summand vanishes, including
when B is zero. Otherwise one power of B is spent on the chosen leg. -/
theorem flux_le (h : Control g v 0 hv le_rfl R L 0)
    (hR : Room g v R d r A B p n s t x y) :
    flux g v x y (counted g v) p n s t ≤
      mass g v * cost d L r A B (total x) (total y) * R.value p n s t := by
  let C := mass g v * fee d L * r * (R.value p n s t * A ^ total x * B ^ (total y - 1))
  calc
    _ ≤ ∑ j, (y j : ℝ) * C := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : y j = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_left (cut_le h hR hj) (Nat.cast_nonneg _)
    _ = (total y : ℝ) * C := by rw [← Finset.sum_mul, ← Nat.cast_sum]; rfl
    _ = _ := by unfold C cost; ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
