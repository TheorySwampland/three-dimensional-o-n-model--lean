module

public import ONModel3D.StatisticalMechanics.CenterKernel.Overlap
public import ONModel3D.StatisticalMechanics.CenterKernel.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Truncate the Gaussian affinity test at a positive threshold and
isolate the transport cost, center-kernel/latent.md, lines 48–63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Predictor.cutoff (R : Predictor E) (v w : E) {a b T : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ht : 0 < T) :
    (a-b)^2 ≤ ‖v-w‖^2 / T + 2 * Real.exp T * (R.error v a + R.error w b) := by
  have hd : |a-b| ≤ 2 := (abs_sub a b).trans ((add_le_add ha hb).trans_eq (by norm_num))
  have ho := R.overlap v w a b
  rw [neg_div] at ho
  have h := CenterKernel.cutoff hd (by positivity : 0 ≤ ‖v-w‖^2 / 4)
    (add_nonneg (R.nonneg v a) (R.nonneg w b)) ht ho
  rwa [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] at h

theorem transport_algebra {δ β L q d : ℝ} (hd : 0 < δ) (hb : 0 < β) (hl : 1 ≤ L)
    (hq : L/16 ≤ q) (hs : 4 * Real.sqrt (2*L) ≤ δ^4 * (L/8))
    (h : 4 * δ^4 * q ≤ (4 * β * d) / (Real.log (2*L)/2) + 4 * Real.sqrt (2*L)) :
    (δ^4 / (64*β)) * L * Real.log (2*L) ≤ d := by
  have ht : 0 < Real.log (2*L) := Real.log_pos (by linarith only [hl])
  have he : δ^4 * (L/8) ≤ (4 * β * d) / (Real.log (2*L)/2) := by
    linarith only [h, hs, mul_le_mul_of_nonneg_left hq (pow_nonneg hd.le 4)]
  rw [le_div_iff₀ (half_pos ht)] at he
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
