module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Geometry

/-! Weighted summation of the two-site bounds, in either order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {h : ℝ}

def total (h : ℝ) (f : I → I → ℝ) : ℝ := h * ∑ i, ∑ j, f i j

theorem total_add (h : ℝ) (f g : I → I → ℝ) :
    total h (fun i j => f i j + g i j) = total h f + total h g := by
  simp only [total, Finset.sum_add_distrib, mul_add]

theorem total_mul (h c : ℝ) (f : I → I → ℝ) :
    total h (fun i j => c * f i j) = c * total h f := by
  simp only [total, ← Finset.mul_sum, mul_left_comm h c]

theorem total_mono {f g : I → I → ℝ} (hh : 0 ≤ h) (he : ∀ i j, f i j ≤ g i j) :
    total h f ≤ total h g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => he i j) hh

theorem total_rows {f : I → I → ℝ} {g : I → ℝ} (he : ∀ i, h * ∑ j, f i j ≤ g i) :
    total h f ≤ ∑ i, g i := by
  rw [total, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => he i

theorem total_cols {f : I → I → ℝ} {g : I → ℝ} (he : ∀ j, h * ∑ i, f i j ≤ g j) :
    total h f ≤ ∑ j, g j := by
  rw [total, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => he j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
