module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum both Wick pairings of the opposite orientation. Each pairing
factors into translated two-point sums on the cell and on the annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice

open History NonGaussian NonGaussian.Threshold NonGaussian.Bridge
open NonGaussian.Long.Outward NonGaussian.Relative.Probe
open Critical (slidingConstant slidingConstant_pos)

theorem upper {ν : State} (hν : IsFreeBoundaryState betaChi ν) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ} {U E : Finset Site} {y : Site},
      0 < R → U ⊆ box (8*R) → y ∈ box (8*R) → E ⊆ ringSites L R →
      ∑ x ∈ U, ∑ z ∈ E, fourPoint ν 0 y x z ≤ C * boxSum ν R ^ 2 := by
  let A (l : ℕ) := slidingConstant * (multiplier l : ℝ)^2
  have hA (l : ℕ) : 0 < A l :=
    mul_pos slidingConstant_pos (pow_pos (Nat.cast_pos.mpr (multiplier_pos l)) _)
  refine ⟨2 * (A 8 * A L), mul_pos zero_lt_two (mul_pos (hA _) (hA _)), ?_⟩
  intro R U E y hr hu hy he
  have h0 : (0 : Site) ∈ box (8*R) := by rw [Critical.mem_box_norm, norm_zero]; positivity
  have hu' (a : Site) (ha : a ∈ box (8*R)) :
      ∑ x ∈ U, twoPoint ν (x-a) ≤ A 8 * boxSum ν R := by
    refine le_trans ?_ (NearLeg.box_multiple hν hr (multiplier_pos 8))
    apply Critical.sum_spinTwoPoint_le (twoPoint_nonneg hν)
    exact fun x hx => sub_box (embed_right 8 (hu hx)) ha
  have he' (b : Site) (hb : b ∈ box (8*R)) :
      ∑ z ∈ E, twoPoint ν (z-b) ≤ A L * boxSum ν R := by
    have ht (z : Site) : twoPoint ν (z-b) = twoPoint ν (b-z) := by
      rw [← twoPoint_neg hν (z-b), neg_sub]
    simp_rw [ht]
    exact column_aux hν hr he (embed_right L hb)
  have hp (a b : Site) (ha : a ∈ box (8*R)) (hb : b ∈ box (8*R)) :
      ∑ x ∈ U, ∑ z ∈ E, twoPoint ν (x-a) * twoPoint ν (z-b) ≤
        A 8 * boxSum ν R * (A L * boxSum ν R) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (hu' a ha) (he' b hb)
      (Finset.sum_nonneg fun _ _ => twoPoint_nonneg hν _) (mul_pos (hA _) (boxSum_pos hν _)).le
  have hw (x z : Site) : fourPoint ν 0 y x z ≤
      twoPoint ν (x-0) * twoPoint ν (z-y) + twoPoint ν (x-y) * twoPoint ν (z-0) := by
    rw [mul_comm (twoPoint ν (x-y))]
    exact sub_nonneg.mp (Relative.Probe.nonneg hν 0 y x z)
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hw x z).trans ?_
  simp_rw [Finset.sum_add_distrib]
  exact (add_le_add (hp 0 y h0 hy) (hp y 0 hy h0)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice
