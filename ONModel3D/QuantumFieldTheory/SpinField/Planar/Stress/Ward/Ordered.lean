module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! A product majorizing magnetic factors outside the stress center. Assigning
each magnetic pair to its earlier slot allows integration in increasing order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace Insertion

/-- Each slot can meet the center, or a strictly later magnetic slot. -/
def orderedWeight (Δ : ℝ) (x : Point 2) {n : ℕ} (y : Config 2 n) : ℝ :=
  ∏ i, (1 + radius (y i - x) ^ (-Δ) +
    ∑ j ∈ Finset.univ.filter (i < ·), radius (y i - y j) ^ (-2*Δ))

theorem one_le_orderedWeight (Δ : ℝ) (x : Point 2) {n : ℕ} (y : Config 2 n) :
    1 ≤ orderedWeight Δ x y := by
  apply Finset.one_le_prod₀
  intro i _
  have hr (p : Point 2) : 0 ≤ radius p := Real.sqrt_nonneg _
  exact (le_add_of_nonneg_right (Real.rpow_nonneg (hr _) _)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hr _) _))

theorem orderedWeight_nonneg (Δ : ℝ) (x : Point 2) {n : ℕ} (y : Config 2 n) :
    0 ≤ orderedWeight Δ x y :=
  zero_le_one.trans (one_le_orderedWeight Δ x y)

theorem orderedWeight_measurable (Δ : ℝ) (n : ℕ) :
    Measurable (fun p : Point 2 × Config 2 n => orderedWeight Δ p.1 p.2) := by
  have hr : Measurable (radius : Point 2 → ℝ) := Geometry.continuous_radius.measurable
  unfold orderedWeight
  fun_prop

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
