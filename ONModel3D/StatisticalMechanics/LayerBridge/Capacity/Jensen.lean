module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Entropy

/-! The two Jensen comparisons at a strong source, ising-ii/center.md,
lines 37–44. A common bound on the mean error under both weights
controls the difference of the log partition functions. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open MeasureTheory LeeYang

variable {I : Type*} [Fintype I] {N : ℕ+} {H G : (I → Spin N) → ℝ}

private theorem mean_tilted (H F : (I → Spin N) → ℝ) :
    mean H F = ∫ σ, F σ ∂(prior I N).tilted H := by
  simp only [mean, partition, integral_tilted, smul_eq_mul, div_mul_eq_mul_div,
    mul_comm (Real.exp _), integral_div]

theorem mean_sub_le_log_partition (hH : Continuous H) (hG : Continuous G) :
    mean H (fun σ => G σ - H σ) ≤ Real.log (partition G) - Real.log (partition H) := by
  rw [mean_tilted]
  exact PhaseDiagram.Quenched.integral_sub_le_logTilt_sub (prior I N) hG hH

theorem log_partition_sub_le (hH : Continuous H) (hG : Continuous G) :
    Real.log (partition G) - Real.log (partition H) ≤ mean G (fun σ => G σ - H σ) := by
  rw [mean_tilted]
  exact PhaseDiagram.Quenched.logTilt_sub_le_integral_sub (prior I N) hG hH

theorem abs_log_partition_sub_le (hH : Continuous H) (hG : Continuous G)
    {D : (I → Spin N) → ℝ} (hD : Continuous D) (hd : ∀ σ, |G σ - H σ| ≤ D σ)
    {c : ℝ} (hc : mean H D ≤ c) (hc' : mean G D ≤ c) :
    |Real.log (partition G) - Real.log (partition H)| ≤ c := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [neg_le, neg_sub]
    exact (log_partition_sub_le hG hH).trans ((mean_mono hH (hH.sub hG) hD fun σ =>
      (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hd σ))).trans hc)
  · exact (log_partition_sub_le hH hG).trans ((mean_mono hG (hG.sub hH) hD fun σ =>
      (le_abs_self _).trans (hd σ)).trans hc')

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
