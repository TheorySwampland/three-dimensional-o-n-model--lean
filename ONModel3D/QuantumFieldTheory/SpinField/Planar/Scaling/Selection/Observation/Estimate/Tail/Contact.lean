module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Test

/-! The cost of removing the diagonal core stays uniform as the
physical support of the smooth probe grows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian MeasureTheory
open Contact (portion portion_bound pair derivative size size_nonneg moment_pair velocity_pair
  mass_row velocity_row)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (p : RealTest)

theorem contact_size (s : Spacing) : size (truncate s p) ≤ size p := by
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (size_le s p) (by positivity))
    (tsum_nonneg fun k => (blockWeight_pos k).le)

theorem contact_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Spacing), s.val ≤ 1 → ∀ (m : ℕ) (a : Spacing),
      0 < m → a.val * m ≤ 1 →
      let g := boxSum ν (2 * m + 1) / boxSum ν (meshRadius a)
      |portion ν a (truncate s p) m (spinMoment ν (fun _ => 0))| ≤ C * g ∧
      |portion ν a (truncate s p) m (velocity ν (fun _ => 0))| ≤ C * g := by
  obtain ⟨L, hL, hl⟩ := lipschitz p
  let S := SchwartzMap.seminorm ℝ 0 0 p
  have hs : 0 ≤ S := apply_nonneg _ _
  let D := 3 * (4 * S + 2 * L)
  have hd : S ≤ D := by unfold D; linarith
  have hd' := hs.trans hd
  refine ⟨size p * D, mul_nonneg (size_nonneg p) hd', fun s hs' m a hm ha => ?_⟩
  let q := truncate s p
  have hq : SchwartzMap.seminorm ℝ 0 0 q ≤ S := seminorm_le s p 0
  have hg := div_nonneg (Threshold.boxSum_pos hν (2 * m + 1)).le
    (Threshold.boxSum_pos hν (meshRadius a)).le
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (contact_size p s) hd') hg
  constructor
  · refine le_trans ?_ he
    apply portion_bound q hν a _ (pair ν) (summable_term (fun _ => 0) (fun _ => q) ν a)
      (moment_pair hν) hd'
    exact fun x => (mass_row q hν hm a x).trans
      (mul_le_mul_of_nonneg_right (hq.trans hd) (Threshold.boxSum_pos hν _).le)
  · refine le_trans ?_ he
    refine portion_bound q hν a _ (fun d => ∑ i, derivative ν i d)
      (hasSum_velocity (fun _ => 0) (fun _ => q) a hν).summable
      (velocity_pair hν) hd' (fun x => ?_)
    refine (velocity_row q hν hm ha hL (hl s hs') x).trans
      (mul_le_mul_of_nonneg_right ?_ (Threshold.boxSum_pos hν _).le)
    unfold D
    gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
