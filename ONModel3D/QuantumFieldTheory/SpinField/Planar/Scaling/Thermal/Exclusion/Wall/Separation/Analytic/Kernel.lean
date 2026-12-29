module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Parallel

/-! A uniform budget for the transport of the three vertical stress
entries, valid for displacements of either sign and every history
of separated insertion sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open QFTInfra.Foundation
open Delete.Exterior.Shell (region fraction cutoff_zero)

private theorem entry {v w s z B t : ℝ} (hb : 0 < B) (ht : |t| ≤ 1)
    (hv : |v| ≤ B) (hw : |w| ≤ B) (hs : |s| ≤ B) (hz : |z| ≤ B) :
    |(1+t*v)*w - (t*s)*z| ≤ (1+B)*B + B*B := by
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  refine add_le_add (mul_le_mul ?_ hw (abs_nonneg _) (by positivity))
    (mul_le_mul ?_ hz (abs_nonneg _) hb.le)
  · refine (abs_add_le ..).trans ?_
    rw [abs_one,abs_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) ht).trans hv)
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hs

theorem smooth (D : ℝ) :
    ∃ δ > (0:ℝ), SmoothKernel (region (Point 2)) fraction δ (matrix D) (test D) := by
  obtain ⟨B,hB,hb⟩ := cost D
  refine ⟨3 * ((1+B)*B + B*B),by positivity,?_,?_,?_⟩
  · intro s _ t ht y _
    have hu (j) : |transport (matrix D) (test D) s t y j| ≤ (1+B)*B + B*B := by
      rw [formula]
      exact entry hB ht (hb ..) (hb ..) (hb ..) (hb ..)
    refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => hu j).trans_eq ?_
    simp
    ring
  · intro s _ t y hy j
    simp [formula,component,cutoff_zero hy]
  intro s _ t j
  simp_rw [formula]
  exact ((continuous_const.add (continuous_const.mul (regular _ _ _))).mul
    (regular _ _ _)).sub ((continuous_const.mul (regular _ _ _)).mul (regular _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
