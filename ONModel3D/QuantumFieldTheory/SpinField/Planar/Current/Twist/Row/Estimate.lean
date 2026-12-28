module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Single

/-! Quantitative absorption for the dimensionless hypotheses in
`RowEstimate`. The multiplier A precedes the choice of any bound D
on the third ratio. The row constant is always three. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open MeasureTheory Filter NonGaussian Threshold
open StatisticalMechanics.PhaseDiagram.Threshold (Side)
open Current.Field (magnet magnet_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem SingleRoot.estimate (hν : IsFreeBoundaryState betaChi ν) (hs : SingleRoot ν) :
    RowEstimate ν := by
  obtain ⟨L,K,hK,h⟩ := hs
  let A := 4 + 4 * factor L * K * volume L
  let δ := min 1 (2 * cost (L+2))⁻¹
  have hf : 0 < factor L := Real.exp_pos _
  have hv := volume_pos L
  have hc := cost_pos (L+2)
  have he : 0 < δ := by unfold δ; positivity
  have he' : δ * cost (L+2) ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le).trans_eq ?_
    field_simp
  have h₄ : 4 ≤ A := le_add_of_nonneg_right (by positivity)
  have hV : 4 * factor L * K * volume L ≤ A := le_add_of_nonneg_left (by norm_num)
  have hF : 4 * factor L * K ≤ A :=
    (le_mul_of_one_le_right (by positivity) (volume_ge L)).trans hV
  refine ⟨A,δ,lt_of_lt_of_le (by norm_num) h₄,he,fun D hD =>
    ⟨rate (L+2) (1+D), 3, rate_pos _ (by positivity), by norm_num, ?_⟩⟩
  intro t b ht hb h₁ h₂ h₃
  have hm := magnet_pos hb
  have hX := boxSum_pos hν t
  have hu := boxDensity_pos hν ht
  have hsmall := (div_le_iff₀ hu).mp h₁
  have hm' : (2 * magnet b)^2 ≤ boxDensity ν t := by
    linarith only [hsmall, mul_le_mul_of_nonneg_right h₄ (sq_nonneg (magnet b)),
      mul_le_mul_of_nonneg_right (show δ ≤ 1 from min_le_left _ _) hu.le]
  have hrow := h t ht b hb (2*magnet b) (by positivity) hm'
  apply of_local hb ht (by positivity) he.le he'
  filter_upwards [hrow, (magnet_limit hb).eventually
    (gt_mem_nhds (show magnet b < 2 * magnet b by linarith))] with P hp hP
  refine single.to_local hb ht (by positivity) hP.le (by linarith only [h₂])
    hK.le hX hD.le he.le ?_ ?_ (hp hP.le)
  · linarith only [(div_le_iff₀ (mul_pos hb hX)).mp h₃, mul_le_mul_of_nonneg_right hF hm.le]
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  rw [boxDensity, ← mul_div_assoc, le_div_iff₀ (pow_pos ht' 3)] at hsmall
  linarith only [hsmall, mul_le_mul_of_nonneg_right hV
    (mul_nonneg (sq_nonneg (magnet b)) (pow_nonneg ht'.le 3))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
