module

public import ONModel3D.StatisticalMechanics.Directional.Information
public import ONModel3D.StatisticalMechanics.CenterKernel.Dual
import Mathlib.Tactic.Linarith

/-! Total variation contracts under the reporting channel on the same
window, ising-ii/random.md, line 32. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

theorem variation_le_window (B : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    M.variation B μ ν ≤ CenterKernel.windowTV B μ ν := by
  rw [M.variation_event]
  refine ciSup_le fun E => ?_
  let p (σ : SpinConfiguration N) := ∑ u ∈ E, M.likelihood B (M.extend B u) σ
  have hc : Continuous p := continuous_finsetSum E fun _ _ => M.likelihood_continuous B _
  let F : C(SpinConfiguration N,ℝ) := ⟨fun σ => p σ - 1/2, hc.sub continuous_const⟩
  have hd : DependsOn (⇑F) (B : Set Site) := by
    intro σ τ h
    exact congrArg (· - 1/2) (Finset.sum_congr rfl fun u _ =>
      M.observation_depends B (M.extend B u) h)
  have hb : ‖F‖ ≤ 1/2 := by
    refine (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun σ => ?_
    have hl : 0 ≤ p σ := Finset.sum_nonneg fun _ _ => (M.likelihood_pos _ _ _).le
    have hu : p σ ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun _ _ _ => (M.likelihood_pos _ _ _).le)).trans_eq (M.sum_likelihood B σ)
    rw [Real.norm_eq_abs]
    change |p σ - 1/2| ≤ 1/2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∫ σ, F σ ∂ρ.toMeasure) = (∑ u ∈ E, M.law B ρ u) - 1/2 := by
    change (∫ σ, p σ - 1/2 ∂ρ.toMeasure) = _
    rw [integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _), integral_const, probReal_univ, one_smul]
    unfold p law mass
    rw [integral_finsetSum _ fun u _ =>
      (M.likelihood_continuous B (M.extend B u)).integrable_of_hasCompactSupport
        (.of_compactSpace _)]
  have h := CenterKernel.test_le_tv B μ ν F hd
  rw [he μ, he ν, sub_sub_sub_cancel_right] at h
  have hn : 0 ≤ CenterKernel.windowTV B μ ν := div_nonneg tvDist_nonneg zero_le_two
  exact h.trans (mul_le_of_le_one_left hn (by linarith only [hb]))

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
