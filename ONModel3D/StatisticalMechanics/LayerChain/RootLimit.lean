module

public import ONModel3D.StatisticalMechanics.LayerChain.Classes
public import ONModel3D.StatisticalMechanics.LayerChain.Interior
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Insertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gibbs limits of uniformly rooted layer chains in center-plane/short.md,
lines 22–24. We apply the logarithmic first-order comparison separately
to both signs of the resampling residual, as in Critical.Replacement.Gibbs. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {u : ℕ → ProbabilityMeasure (SpinConfiguration N)}
    (hg : IsGibbsState β μ)
    (h : ∀ n : ℕ, ∀ H : SpinConfiguration N → ℝ, Continuous H →
      DependsOn H (box (2*n+1) : Set Site) → (∫ σ, Real.exp (H σ) ∂μ.toMeasure) ≤ 1 →
      (∫ σ, H σ ∂(u n).toMeasure) ≤
        620 * |β| * ((box (2*n+1) \ box (2*n)).card : ℝ))

include hg h

private theorem log_le_of_rooted_cluster
    (hc : MapClusterPt ν atTop (fun n => rooted n (u n)))
    (Λ : Finset Site) {S : Finset Site} (F : C(Pattern N S, ℝ)) {b c : ℝ}
    (hb : 0 < b) (hp : ∀ σ, 0 < b + c * residual β Λ F σ) :
    (∫ σ, Real.log (b + c * residual β Λ F σ) ∂ν.toMeasure) ≤ Real.log b := by
  obtain ⟨m, p, _, hd⟩ := exists_coloring (window Λ S)
  let L : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => Real.log (b + c * residual β Λ F σ),
      (continuous_const.add ((residual β Λ F).continuous.const_mul c)).log
        (fun σ => (hp σ).ne')⟩
  obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have hl := ((ProbabilityMeasure.continuous_integral_continuousMap L).tendsto ν).comp hu
  have hr := (boundary_ratio.const_mul ((m : ℝ) * (620 * |β|))).add_const (Real.log b)
  rw [mul_zero, zero_add] at hr
  refine le_of_tendsto_of_tendsto hl (hr.mono_left hU) ?_
  filter_upwards [(eventually_interior (window Λ S)).filter_mono hU] with n hn
  have hcard : 0 < ((box n).card : ℝ) := by rw [Pressure.box_card]; positivity
  have he := sum_log_residual_le hg Λ F p hd hb hp hn (h n)
  dsimp only [Function.comp_apply]
  rw [integral_rooted n (u n) L.continuous, ← mul_div_assoc, div_le_iff₀ hcard,
    add_mul, div_mul_cancel₀ _ hcard.ne', mul_comm (Real.log b), mul_assoc]
  exact he

private theorem residual_le_of_rooted_cluster
    (hc : MapClusterPt ν atTop (fun n => rooted n (u n)))
    (Λ : Finset Site) {S : Finset Site} (F : C(Pattern N S, ℝ)) (c : ℝ) :
    c * (∫ σ, residual β Λ F σ ∂ν.toMeasure) ≤ 0 := by
  let Z := residual β Λ F
  let b := |c| * ‖Z‖
  let D (σ : SpinConfiguration N) := b + c * Z σ
  have hD : Continuous D := continuous_const.add (Z.continuous.const_mul _)
  have hb : 0 ≤ b := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hp (σ) : 0 ≤ D σ := by
    have ha : |c * Z σ| ≤ b := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using Z.norm_coe_le_norm σ) (abs_nonneg c)
    exact neg_le_iff_add_nonneg'.mp (neg_le.mp ((neg_le_abs _).trans ha))
  have he : (∫ σ, D σ ∂ν.toMeasure) ≤ b := by
    apply Infrared.integral_le_of_log_one_add ν.toMeasure D hD hp hb
    intro t ht
    have hx (σ) : 1 + t * D σ = (1 + t*b) + (t*c) * residual β Λ F σ := by
      unfold D Z
      ring
    simp_rw [hx]
    apply log_le_of_rooted_cluster hg h hc Λ F (by positivity)
    intro σ
    rw [← hx]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.le (hp σ))
  have hi := Z.continuous.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  unfold D at he
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul] at he
  change c * (∫ σ, Z σ ∂ν.toMeasure) ≤ 0
  linarith only [he]

theorem gibbs_of_rooted_cluster (hc : MapClusterPt ν atTop (fun n => rooted n (u n))) :
    IsGibbsState β ν := by
  apply (isGibbsState_iff _ _).mpr
  intro Λ S F
  have hz : (∫ σ, residual β Λ F σ ∂ν.toMeasure) = 0 := by
    linarith only [residual_le_of_rooted_cluster hg h hc Λ F 1,
      residual_le_of_rooted_cluster hg h hc Λ F (-1)]
  change (∫ σ, observe F σ - resample β Λ (observe F) σ ∂ν.toMeasure) = 0 at hz
  rw [integral_sub ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _))]
    at hz
  exact sub_eq_zero.mp hz

theorem tendsto_rooted (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = μ) :
    Tendsto (fun n => rooted n (u n)) atTop (𝓝 μ) :=
  tendsto_nhds_of_unique_mapClusterPt fun ν hc =>
    hu ν (stationary_of_rooted_cluster hc) (gibbs_of_rooted_cluster hg h hc)

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
