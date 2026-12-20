module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Definition

/-! Split periodic susceptibility into a projected box and its complement,
continuity/cut.md, lines 115–125 and os/vector/fixed.md, lines 44–54. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open QuantumFieldTheory.SpinField

def outside (L : Side) (m : ℕ) : Finset (Cube L) :=
  Finset.univ \ (box m).image (project L)

def tail (N : ℕ+) (β : ℝ) (L : Side) (m : ℕ) : ℝ :=
  ∑ y ∈ outside L m, pair N β (project L) 0 y

variable (N : ℕ+) {β : ℝ}

theorem tail_nonneg (hb : 0 ≤ β) (L : Side) (m : ℕ) : 0 ≤ tail N β L m :=
  Finset.sum_nonneg fun y _ => pair_nonneg N hb L y

theorem tail_le_chi (hb : 0 ≤ β) (L : Side) (m : ℕ) : tail N β L m ≤ chi N β L :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => pair_nonneg N hb L y

private theorem chi_split (β : ℝ) (L : Side) (m : ℕ) :
    chi N β L = (∑ y ∈ (box m).image (project L), pair N β (project L) 0 y) + tail N β L m := by
  rw [chi, whole, ← Finset.sum_sdiff (Finset.subset_univ ((box m).image (project L))), add_comm]
  rfl

theorem chi_le_add_tail (_hb : 0 ≤ β) (L : Side) (m : ℕ) :
    chi N β L ≤ ((box m).card : ℝ) + tail N β L m := by
  rw [chi_split N β L m]
  refine add_le_add_left ?_ _
  calc
    _ ≤ ∑ _y ∈ (box m).image (project L), (1 : ℝ) := by
      refine Finset.sum_le_sum fun y hy => ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      rw [← pair_eq]
      exact (le_abs_self _).trans (abs_spinTwoPoint_le_one _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr Finset.card_image_le

theorem chi_eq_add_tail (_hb : 0 ≤ β) (L : Side) (m : ℕ)
    (hi : Set.InjOn (project L) (box m : Set Site)) :
    chi N β L = Critical.susceptibility (torusState N β (project L)) m + tail N β L m := by
  rw [chi_split N β L m, Finset.sum_image hi, Critical.susceptibility]
  simp only [pair_eq]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
end
