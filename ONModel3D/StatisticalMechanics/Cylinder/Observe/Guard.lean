module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Test
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! A fixed bounded continuous envelope for the error of a moving test on a proper space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

variable {E : Type} [NormedAddCommGroup E] {B : ℝ}

theorem cap_bound (hB : 0 ≤ B) (k : ℕ) (z : E) :
    ‖min B ((‖z‖+1) / (k+1 : ℝ))‖ ≤ B := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact min_le_left _ _

def cap (hB : 0 ≤ B) (k : ℕ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => min B ((‖z‖+1) / (k+1 : ℝ)))
    (by fun_prop) B (cap_bound hB k)

theorem cap_zero (hB : 0 ≤ B) (z : E) : Tendsto (fun k => cap hB k z) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (k+1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := B)).min
    ((tendsto_const_nhds (x := ‖z‖+1)).div_atTop ht)
  rw [min_eq_right hB] at h
  exact h

theorem eventually_cap [ProperSpace E] (hB : 0 ≤ B)
    {f : ℕ → E →ᵇ ℝ} {F : E →ᵇ ℝ}
    (hb : ∀ n z, ‖f n z - F z‖ ≤ B)
    (hc : ∀ z, Tendsto (fun p : ℕ × E => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z))) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ z, ‖f n z - F z‖ ≤ cap hB k z := by
  let K := Metric.closedBall (0:E) (B*(k+1 : ℝ))
  have hk : IsCompact K := isCompact_closedBall _ _
  have he : ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝ˢ K, ‖f p.1 p.2 - F p.2‖ < 1 / (k+1 : ℝ) := by
    refine hk.mem_prod_nhdsSet_of_forall fun z _ => ?_
    have hz := ((hc z).sub ((F.continuous.tendsto z).comp tendsto_snd)).norm
    simp only [sub_self, norm_zero] at hz
    exact hz.eventually (gt_mem_nhds (by positivity))
  filter_upwards [he.curry] with n hn z
  refine le_min (hb n z) ?_
  by_cases hz : z ∈ K
  · exact (le_of_lt (subset_of_mem_nhdsSet hn hz)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg z)) (by positivity))
  · simp only [K, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    exact (hb n z).trans ((le_div_iff₀ (by positivity)).mpr
      (hz.le.trans (le_add_of_nonneg_right zero_le_one)))

variable [MeasurableSpace E] [OpensMeasurableSpace E]
  {V : Type} [MeasurableSpace V] {ν : Measure V} {Y : V → E} {b : V → ℝ}

theorem integral_cap (hB : 0 ≤ B) (hY : Measurable Y) (hb : Integrable b ν) :
    Tendsto (fun k => ∫ z, cap hB k (Y z) * b z ∂ν) atTop (𝓝 0) := by
  suffices h : Tendsto (fun k => ∫ z, cap hB k (Y z) * b z ∂ν) atTop
      (𝓝 (∫ _ : V, (0:ℝ) ∂ν)) by simpa only [integral_zero] using h
  refine tendsto_integral_of_dominated_convergence (fun z => B * ‖b z‖)
    (fun k => (Hellinger.test_int (cap hB k) hY hb).aestronglyMeasurable)
    (hb.norm.const_mul B) (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (cap_bound hB k _) (norm_nonneg _)
  · simpa only [zero_mul] using (cap_zero hB (Y z)).mul_const (b z)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe
end
