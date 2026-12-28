module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split.Limit

/-! The same-sign pair is large throughout a distant window. Summing the
triangle first and keeping the last marked leg in the two-visit estimate
eliminates the need to choose good sites or invert individual legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split

open MeasureTheory NonGaussian Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {h D : ℝ} {s : Finset Site}

theorem leg_nonneg (hh : 0 < h) (x : Site) : 0 ≤ leg h x := by
  obtain ⟨hr,hp,_⟩ := row_bounds hh x
  exact (add_nonneg (mul_nonneg (harmonic_pos hh).le (magnet_pos hh).le)
    (hr.trans hp)).trans (leg_bounds hh x).1

theorem pair_nonneg (hh : 0 < h) (x : Site) : 0 ≤ twoPoint (state h) x :=
  (sq_nonneg _).trans (field_lower hh x)

theorem triangle_sum (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h)
    (hd : ∑ x ∈ s, twoPoint (state h) x ≤ D) :
    magnet h * (∑ x ∈ s, ∑ y ∈ s, Bridge.fourPoint ν x y 0 0) ≤
      2 * (∑ x ∈ s, leg h x) * D := by
  let G := twoPoint (state h)
  have ht := Finset.sum_le_sum (s := s) fun x _ =>
    Finset.sum_le_sum (s := s) fun y _ => triple_mark hν hh x y
  change _ ≤ ∑ x ∈ s, ∑ y ∈ s, (leg h x * G y + leg h y * G x) at ht
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at ht
  have hl : 0 ≤ ∑ x ∈ s, leg h x := Finset.sum_nonneg fun x _ => leg_nonneg hh x
  refine ht.trans ?_
  rw [← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

private theorem ordered_sum (hh : 0 < h)
    (hd : ∑ x ∈ s, twoPoint (state h) x ≤ D)
    (hr : ∀ y ∈ s, ∑ x ∈ s, twoPoint (state h) (y-x) ≤ D) :
    (∑ x ∈ s, ∑ y ∈ s, same h x *
      (magnet h * (twoPoint (state h) (y-x) + twoPoint (state h) x)) * leg h y) ≤
      magnet h ^ 3 * (2*D) * (∑ y ∈ s, leg h y) := by
  have hm := magnet_pos hh
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (leg_nonneg hh y)
  calc
    _ ≤ ∑ x ∈ s, magnet h^3 *
        (twoPoint (state h) (y-x) + twoPoint (state h) x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_right (same_bounds hh x).2
        (mul_nonneg hm.le (add_nonneg (pair_nonneg hh _) (pair_nonneg hh _)))
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (hr y hy) hd) (by positivity)

theorem mark_sum (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (hD : 0 ≤ D)
    (hfar : ∀ x ∈ s, twoPoint ν x ≤ magnet h ^ 2 / 2)
    (hd : ∑ x ∈ s, twoPoint (state h) x ≤ D)
    (hr : ∀ y ∈ s, ∑ x ∈ s, twoPoint (state h) (y-x) ≤ D) :
    magnet h * (∑ x ∈ s, leg h x) ≤ 32 * harmonic h * D := by
  have hm := magnet_pos hh
  have hu := harmonic_pos hh
  have hl : 0 ≤ ∑ x ∈ s, leg h x := Finset.sum_nonneg fun x _ => leg_nonneg hh x
  rcases hl.eq_or_lt with he|hp
  · rw [← he,mul_zero]; positivity
  have ht : magnet h ^ 2 / 2 * (∑ x ∈ s, leg h x) ≤
      ∑ x ∈ s, same h x * leg h x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (le_trans ?_ (field_bounds hν hh x).2.2) (leg_nonneg hh x)
    linarith only [hfar x hx]
  have hs := (pow_le_pow_left₀ (mul_nonneg (by positivity) hl) ht 2).trans
    ((window hh s).trans (mul_le_mul_of_nonneg_left (ordered_sum hh hd hr) (by positivity)))
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hm 3) hp)
  linarith only [hs]

/-- The full three-point mass from the free state is bounded using the
positive-field second harmonic. A bound on the shifted row suffices
for any finite set outside the magnetization scale. -/
theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (hD : 0 ≤ D)
    (hfar : ∀ x ∈ s, twoPoint ν x ≤ magnet h ^ 2 / 2)
    (hd : ∑ x ∈ s, twoPoint (state h) x ≤ D)
    (hr : ∀ y ∈ s, ∑ x ∈ s, twoPoint (state h) (y-x) ≤ D) :
    magnet h ^ 2 * (∑ x ∈ s, ∑ y ∈ s, Bridge.fourPoint ν x y 0 0) ≤
      64 * harmonic h * D^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (triangle_sum hν hh hd) (magnet_pos hh).le
  have h₂ := mul_le_mul_of_nonneg_right (mark_sum hν hh hD hfar hd hr) hD
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split
