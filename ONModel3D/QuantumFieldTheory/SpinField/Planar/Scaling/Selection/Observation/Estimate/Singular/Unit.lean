module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! The natural size of a single spin at the current box scale is
the square root of the magnetic density. It cancels the entire spin
normalization and leaves only the inverse box volume on each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory
open Contact (size sample_sum size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}

def unit (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) : ℝ :=
  amplitude ν (meshRadius a) * boxSum ν (meshRadius a)

theorem unit_pos (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) : 0 < unit ν a :=
  mul_pos (amplitude_pos (Threshold.twoPoint_nonneg hν) (meshRadius_pos a))
    (Threshold.boxSum_pos hν _)

theorem cancel_unit (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) :
    amplitude ν (meshRadius a) * unit ν a * (meshRadius a : ℝ) ^ 3 = 1 := by
  have h : amplitude ν (meshRadius a) ^ 2 *
      ((meshRadius a : ℝ) ^ 3 * boxSum ν (meshRadius a)) = 1 :=
    amplitude_sq_mul (Threshold.twoPoint_nonneg hν) (meshRadius_pos a)
  calc
    _ = amplitude ν (meshRadius a) ^ 2 *
        ((meshRadius a : ℝ) ^ 3 * boxSum ν (meshRadius a)) := by unfold unit; ring
    _ = _ := h

theorem unit_sq (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) :
    unit ν a ^ 2 = Threshold.boxDensity ν (meshRadius a) := by
  have hR : 0 < (meshRadius a : ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
  rw [Threshold.boxDensity, eq_div_iff (by positivity)]
  calc
    _ = (amplitude ν (meshRadius a) * unit ν a * (meshRadius a : ℝ) ^ 3) *
          boxSum ν (meshRadius a) := by unfold unit; ring
    _ = _ := by rw [cancel_unit hν, one_mul]

theorem unit_eq (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) :
    unit ν a = Real.sqrt (Threshold.boxDensity ν (meshRadius a)) := by
  rw [← unit_sq hν, Real.sqrt_sq (unit_pos hν a).le]

theorem sample_unit (hν : IsFreeBoundaryState betaChi ν) (a : Spacing)
    (p : RealTest) (Z : Finset Site) :
    ∑ z ∈ Z, |sampleCoeff ν a p z| * unit ν a ≤ size p := by
  obtain ⟨hs, ht⟩ := sample_sum p a
  have hu := (hs.sum_le_tsum Z (fun _ _ => abs_nonneg _)).trans ht
  have ha := (amplitude_pos (Threshold.twoPoint_nonneg hν) (meshRadius_pos a)).le
  simp only [sampleCoeff, abs_mul, abs_of_nonneg ha, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg ha (unit_pos hν a).le)).trans_eq
    (by rw [← mul_assoc, cancel_unit hν, one_mul])

theorem unit_mass (hν : IsFreeBoundaryState betaChi ν) (a : Spacing)
    (f : Fin n → RealTest) (X : Finset (Fin n → Site)) :
    ∑ x ∈ X, |weight ν a f x| * unit ν a ^ n ≤ ∏ j, size (f j) := by
  let T (j : Fin n) := X.image (fun x => x j)
  have hX : X ⊆ Fintype.piFinset T :=
    fun x hx => Fintype.mem_piFinset.mpr fun _ => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  let g (j : Fin n) (z : Site) := |sampleCoeff ν a (f j) z| * unit ν a
  have hg (j z) : 0 ≤ g j z := mul_nonneg (abs_nonneg _) (unit_pos hν a).le
  have ht : ∏ j, ∑ z ∈ T j, g j z ≤ ∏ j, size (f j) :=
    Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hg _ _)
      (fun j _ => sample_unit hν a (f j) (T j))
  rw [Finset.prod_univ_sum T g] at ht
  refine (Finset.sum_le_sum_of_subset_of_nonneg hX
    (fun x _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (unit_pos hν a).le n))).trans ?_
  simpa only [g, Finset.prod_mul_distrib, Fin.prod_const, weight, Finset.abs_prod] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
end
