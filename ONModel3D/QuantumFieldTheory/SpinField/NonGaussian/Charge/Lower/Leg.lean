module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower.Point
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Overlap

/-! Control the average of the two oppositely oriented magnetic legs.
Only one of them needs a separated pointwise estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {R M : ℕ} {D E : Finset Site}

theorem separated_dist (hs : Separated ν M R D E) {x y : Site} (hx : x ∈ D) (hy : y ∈ E) :
    (R : ℝ) ≤ M * dist y x := by
  have hd := dist_le_pi_dist y x 0
  rw [Int.dist_eq] at hd
  have hl : (R : ℝ) ≤ (M : ℝ) * (-(x 0 : ℝ)) := by exact_mod_cast hs.far_left x hx
  have hr : (R : ℝ) ≤ (M : ℝ) * (y 0 : ℝ) := by exact_mod_cast hs.far_right y hy
  have h := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hd) (Nat.cast_nonneg (α := ℝ) M)
  linarith only [hl,hr,h,Nat.cast_nonneg (α := ℝ) R]

theorem sum_fusion_le (hν : IsFreeBoundaryState β ν) (hD : D ⊆ box R) :
    (∑ x ∈ D, fusion ν R x) ≤
      (box R).card * scale ν R * Real.sqrt (overlap ν R / mass ν R) := by
  have hY := mass_pos hν R
  have hV : 0 < ((box R).card : ℝ) := Nat.cast_pos.mpr (card_box_pos R)
  have hp := overlap_nonneg ν R
  have hb := scale_pos hν R
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,scale_sq hν,Real.sq_sqrt (by positivity)]
  refine (sum_fusion_sq_le ν hD).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hD)) hp).trans_eq (by field_simp)

theorem leg_le (hν : IsFreeBoundaryState β ν)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hv : variance ν R ≤ B * (box R).card * boxSum ν R)
    {x y : Site}
    (hf : Dipole.fixedAverage ν R x y ≤
      A * Real.sqrt (Dipole.magnetic ν R) * Real.sqrt (Dipole.harmonic ν R)) :
    leg ν R x y ≤ (A * Real.sqrt B) * boxSum ν R * scale ν R := by
  have hw := weight_pos hν R
  have hX := Threshold.boxSum_pos hν R
  have hV : 0 < ((box R).card : ℝ) := Nat.cast_pos.mpr (card_box_pos R)
  have hs := scale_pos hν R
  have hvar := variance_pos hν R
  have hh : Real.sqrt (Dipole.magnetic ν R) ≤
      weight ν R * Real.sqrt B * boxSum ν R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (Dipole.magnetic_pos hν _).le,mul_pow,mul_pow,weight_sq hν,
      Real.sq_sqrt hB.le,Dipole.magnetic]
    field_simp
    linarith only [hv]
  apply le_of_mul_le_mul_left _ hw
  exact (hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hA.le)
    hs.le)).trans_eq (by unfold scale Dipole.harmonic; ring)

theorem product_sum_le (hν : IsFreeBoundaryState β ν) (hs : Separated ν M R D E)
    {A : ℝ} (hA : 0 < A)
    (hleg : ∀ x ∈ D, ∀ y ∈ E, leg ν R y x ≤ A * boxSum ν R * scale ν R) :
    (∑ x ∈ D, ∑ y ∈ E, leg ν R x y * leg ν R y x) ≤
      A * boxSum ν R * variance ν R * (box R).card * (mass ν R / (box R).card) *
        Real.sqrt (overlap ν R / mass ν R) := by
  have hX := Threshold.boxSum_pos hν R
  have hb := scale_pos hν R
  have hv := variance_pos hν R
  have h (x) (hx : x ∈ D) : (∑ y ∈ E, leg ν R x y * leg ν R y x) ≤
      variance ν R * fusion ν R x * (A * boxSum ν R * scale ν R) := by
    rw [← sum_legs hν,Finset.sum_mul]
    refine (Finset.sum_le_sum (s := E) (fun y hy =>
      mul_le_mul_of_nonneg_left (hleg x hx y hy) (leg_nonneg hν R x y))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hs.right fun y _ _ =>
      mul_nonneg (leg_nonneg hν R x y) (by positivity)
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_mul,← Finset.mul_sum,← scale_sq hν]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_fusion_le hν hs.left) hv.le) (by positivity)).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower
end
