module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Couple
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Drop

/-! The reflected estimates of large-charge/tensorhardy.md, (8), (9), and of
continuity/prediction.md, (6), for the boundary states. Together with the
exchange of labels they supply all inputs of the module on growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open MeasureTheory
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Comparison of two radii, prediction.md (6). -/
theorem axial_ratio (h : BoundaryState β ν) (i j : Fin N) :
    ∃ C : ℝ, 0 < C ∧ ∀ r s : ℕ, 1 ≤ r → r ≤ s →
      axial i j ν s ≤ C * ((r : ℝ) / s) * axial i j ν r := by
  obtain ⟨C, hC, hc⟩ := Axis.IsReading.ratio
  exact ⟨C, hC, hc (Axis.reading_one h i j)⟩

theorem reflected (hij : i ≠ j) (h : BoundaryState β ν) : Growth.Reflected i j ν where
  drop A := by
    obtain ⟨C, hC, hr⟩ := axial_ratio h i j
    obtain ⟨m, hm⟩ := exists_nat_ge (|A| * C)
    refine ⟨m + 1, m.succ_pos, fun r hr1 => ?_⟩
    have h0 := axial_nonneg (i := i) (j := j) h r
    have h1 := axial_nonneg (i := i) (j := j) h ((m + 1) * r)
    have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hs := hr r ((m + 1) * r) hr1 (Nat.le_mul_of_pos_left r m.succ_pos)
    have he : (r : ℝ) / ((m + 1) * r : ℕ) = ((m : ℝ) + 1)⁻¹ := by
      push_cast
      field_simp
    rw [he] at hs
    calc A * axial i j ν ((m + 1) * r) ≤ |A| * axial i j ν ((m + 1) * r) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) h1
      _ ≤ |A| * (C * ((m : ℝ) + 1)⁻¹ * axial i j ν r) :=
          mul_le_mul_of_nonneg_left hs (abs_nonneg A)
      _ = |A| * C / ((m : ℝ) + 1) * axial i j ν r := by ring
      _ ≤ 1 * axial i j ν r := by
          refine mul_le_mul_of_nonneg_right ?_ h0
          rw [div_le_one (by positivity)]
          linarith only [hm]
      _ = _ := one_mul _
  chain c := by
    refine ⟨44 * max c 1, fun r hr hg x u v hu hv => ?_⟩
    rw [Growth.triple_translate h.stationary]
    exact triple_chain hij h hr (le_max_right _ _) (hg.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (axial_nonneg h _))) hu hv
  mirror c := by
    refine ⟨3880 * max c 1 ^ 6, fun r s hr hs hgr hgs x y hxr hxs => ?_⟩
    exact couple hij h hr hs (le_max_right _ _) (hgr.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (axial_nonneg h _))) (hgs.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (axial_nonneg h _))) hxr hxs

/-- The inputs of the module on growth hold for every number of components. -/
theorem inputs (N : ℕ+) : Growth.Inputs N := fun _ _ _ _ hij h => ⟨exchange hij h, reflected hij h⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
