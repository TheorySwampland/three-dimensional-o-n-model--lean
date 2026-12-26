module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior.Strip

/-! Deep stops in the thin strip are controlled by ordinary correlations.
Outside the strip, reflection retains the second harmonic at distance l
and the remaining pair is summed by layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open NonGaussian Threshold Bridge.Prediction Scaling.Endpoint

variable {ν : State}

namespace Interior

private theorem split_visit (hν : IsFreeBoundaryState betaChi ν) (hr : Reflection ν)
    {R l : ℕ} (hR : 16 ≤ R) (hl : 1 ≤ l) (hlR : 8*l ≤ R) (e : Side) {y : Site}
    (hy : y ∈ box R) :
    (if l < depth R e y then twoPoint ν (mirror R e y - y) * visit ν R y else 0) ≤
      (if l < depth R e y ∧ transverse y ≤ l then
        twoPoint ν (mirror R e y - y) * visit ν R y else 0) +
      Real.sqrt 2 * Qualification.amplitude ν l *
        (if l < depth R e y ∧ l < transverse y then
          axial ν (depth R e y) * axial ν (transverse y) else 0) := by
  by_cases hd : l < depth R e y
  · rcases le_or_gt (transverse y) l with ht | ht
    · simp only [hd, ht, not_lt.mpr ht, and_self, and_false, ↓reduceIte, mul_zero, add_zero, le_refl]
    simp only [hd, ht, not_le.mpr ht, and_self, and_false, ↓reduceIte, zero_add]
    have hb := Qualification.amplitude_pos hν l
    refine (mul_le_mul_of_nonneg_left (hr R hR l hl hlR y hy ht)
      (twoPoint_nonneg hν _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mirror_le hν R e y) (axial_nonneg hν _)) (by positivity)
  simp [hd]

theorem of_estimates (hν : IsFreeBoundaryState betaChi ν) (hr : Reflection ν)
    (ht : Strip ν) (hg : Geometry ν) : Interior ν := by
  obtain ⟨C, hC, hc⟩ := ht
  obtain ⟨D, _, hd⟩ := hg
  let K := max C (Real.sqrt 2 * D)
  refine ⟨K, hC.trans_le (le_max_left _ _), fun R hR l hl hlR e => ?_⟩
  have hb := Qualification.amplitude_pos hν l
  have ha := zero_lt_one.trans_le (one_le_prefixMaximum hν (by omega : 1 ≤ R))
  unfold deep
  refine (Finset.sum_le_sum fun y hy => split_visit hν hr hR hl hlR e hy).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add K]
  refine add_le_add ((hc R hR l hl hlR e).trans ?_)
    ((mul_le_mul_of_nonneg_left (hd R hR l hl hlR e) (by positivity)).trans ?_)
  · rw [mul_div_assoc, mul_assoc C]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · calc
      _ = Real.sqrt 2 * D * (prefixMaximum ν R ^ 2 * Real.sqrt ((R : ℝ) / l) *
          Qualification.amplitude ν l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Interior

/-- The deep contribution to the two-scale bound in foldcharge.md (2),
including both orientations of each of the three coordinate planes. -/
theorem interior (hν : IsFreeBoundaryState betaChi ν) : Interior ν :=
  Interior.of_estimates hν (Interior.reflection hν) (Interior.strip hν) (Interior.geometry hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
