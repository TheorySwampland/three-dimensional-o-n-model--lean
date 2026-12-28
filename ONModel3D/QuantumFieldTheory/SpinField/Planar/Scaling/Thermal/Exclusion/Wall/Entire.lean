module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Series
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Tannery

/-! A single subfilter of the physical limit suffices at arbitrarily large
real doses. The renormalized denominator has an entire subsequential
limit with constant coefficient one. This avoids a uniform lower bound
on the partition function or a prescribed zero-free interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter PowerSeries Thermal.Dose
open scoped Topology

variable {ι : Type*} {l : Filter ι} {P : ι → PowerSeries ℝ} {C c : ℝ}

/-- Multiplying by the dose changes the exponential factor only. -/
private theorem at_dose (hC : 0 < C) (q : ℝ) (k : ℕ) :
    ‖q‖ ^ k * majorant C c k ≤ majorant ((1 + ‖q‖) * C) c k := by
  have hp : ‖q‖ ^ k ≤ (1 + ‖q‖) ^ (k + 1) := by
    rw [pow_succ]
    exact (pow_le_pow_left₀ (norm_nonneg q) (le_add_of_nonneg_left zero_le_one) k).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _)))
  unfold majorant
  rw [mul_pow, mul_assoc ((1 + ‖q‖) ^ (k + 1))]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

theorem summable_at_dose {A : PowerSeries ℝ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ k, ‖coeff k A‖ ≤ majorant C c k) (q : ℝ) :
    Summable (term A q) := by
  refine (summable_majorant (by positivity : 0 < (1 + ‖q‖) * C) hc).of_norm_bounded fun k => ?_
  rw [term, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (h k) (by positivity)).trans (at_dose hC q k)

theorem value_limit (hC : 0 < C) (hc : 0 < c)
    (hb : ∀ᶠ i in l, ∀ k, ‖coeff k (P i)‖ ≤ majorant C c k)
    {a : ℕ → ℝ} (ha : ∀ k, Tendsto (fun i => coeff k (P i)) l (𝓝 (a k))) (q : ℝ) :
    Tendsto (fun i => value (P i) q) l (𝓝 (∑' k, q ^ k * a k)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun i => term (P i) q)
    (g := fun k => q ^ k * a k)
    (summable_majorant (by positivity : 0 < (1 + ‖q‖) * C) hc)
    (fun k => (ha k).const_mul (q ^ k)) ?_
  filter_upwards [hb] with i hi k
  rw [term, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (hi k) (by positivity)).trans (at_dose hC q k)

private theorem nonzero_doses (hC : 0 < C) (hc : 0 < c)
    {a : ℕ → ℝ} (ha : ∀ k, ‖a k‖ ≤ majorant C c k) (h0 : a 0 = 1) :
    ∃ᶠ q : ℝ in atTop, (∑' k, q ^ k * a k) ≠ 0 := by
  let F := FormalMultilinearSeries.ofScalars ℝ a
  have hr : F.radius = ⊤ := by
    apply F.radius_eq_top_of_summable_norm
    intro r
    refine (summable_majorant (by positivity : 0 < (1 + ‖(r : ℝ)‖) * C) hc).of_norm_bounded
      fun k => ?_
    dsimp only [F]
    rw [norm_mul, norm_norm, norm_pow, FormalMultilinearSeries.ofScalars_norm, mul_comm]
    exact (mul_le_mul_of_nonneg_left (ha k) (by positivity)).trans (at_dose hC r k)
  have han : AnalyticOnNhd ℝ F.sum Set.univ := by
    simpa [hr] using F.analyticOnNhd
  have hsum (q : ℝ) : F.sum q = ∑' k, q ^ k * a k := by
    refine (FormalMultilinearSeries.ofScalars_sum_eq a q).trans (tsum_congr fun k => ?_)
    rw [smul_eq_mul, mul_comm]
  rw [Filter.Frequently]
  intro h
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 h
  have he : F.sum =ᶠ[𝓝 (Q + 1)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (by linarith : Q < Q + 1)] with q hq
    exact (hsum q).trans (not_not.mp (hQ q (le_of_lt hq)))
  have hz : F.sum 0 = 0 := han.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ _) he (Set.mem_univ _)
  have ho : F.sum 0 = 1 := by
    exact (FormalMultilinearSeries.ofScalarsSum_zero a).trans (by simp [h0])
  exact one_ne_zero (ho.symm.trans hz)

/-- The same ultrafilter works for all the good doses. -/
theorem denominator [l.NeBot] (hC : 0 < C) (hc : 0 < c)
    (hb : ∀ᶠ i in l, ∀ k, ‖coeff k (P i)‖ ≤ majorant C c k)
    (h0 : ∀ᶠ i in l, constantCoeff (P i) = 1) :
    ∃ᶠ q : ℝ in atTop, ∃ z : ℝ, z ≠ 0 ∧
      Tendsto (fun i => value (P i) q) (Ultrafilter.of l : Filter ι) (𝓝 z) := by
  let U := Ultrafilter.of l
  have hu : (U : Filter ι) ≤ l := Ultrafilter.of_le _
  have h (k : ℕ) : ∃ z : ℝ, ‖z‖ ≤ majorant C c k ∧
      Tendsto (fun i => coeff k (P i)) (U : Filter ι) (𝓝 z) := by
    have hm : Metric.closedBall (0 : ℝ) (majorant C c k) ∈ U.map (fun i => coeff k (P i)) := by
      apply Ultrafilter.mem_map.mpr
      filter_upwards [hb.filter_mono hu] with i hi
      exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hi k)
    obtain ⟨z, hz, ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
    exact ⟨z, by simpa [Metric.mem_closedBall] using hz, ht⟩
  choose a ha ht using h
  have hz : a 0 = 1 := by
    apply tendsto_nhds_unique (ht 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [h0.filter_mono hu] with i hi
    rw [coeff_zero_eq_constantCoeff_apply, hi]
  exact (nonzero_doses hC hc ha hz).mono fun q hq =>
    ⟨_, hq, value_limit hC hc (hb.filter_mono hu) ht q⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
