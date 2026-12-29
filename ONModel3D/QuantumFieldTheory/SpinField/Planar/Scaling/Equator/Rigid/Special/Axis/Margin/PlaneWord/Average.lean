module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Continuity
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith

/-! The finite product of time mollifiers is an approximate identity at the prescribed time word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord

open Filter MeasureTheory Set
open scoped Topology BigOperators

variable {k : ℕ}

private theorem timeWeight_eventually {δ : ℝ} (hδ : 0 < δ) (t : Fin k → ℝ) :
    ∀ᶠ n in atTop, ∀ u, timeWeight n t u ≠ 0 → u ∈ Metric.ball t δ := by
  filter_upwards [slabTime_shrinks δ hδ] with n hn u hu
  apply (dist_pi_lt_iff hδ).mpr
  intro i
  have hi : slabTime n (u i - t i) ≠ 0 := fun he =>
    hu (Finset.prod_eq_zero (Finset.mem_univ i) he)
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hn (subset_tsupport _ hi)

/-- Only continuity in an open neighborhood of the prescribed times is needed for the average. -/
theorem time_average_limit {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    {F : (Fin k → ℝ) → ℝ} (hF : ContinuousOn F U) {t : Fin k → ℝ} (ht : t ∈ U) :
    Tendsto (fun n => ∫ u, timeWeight n t u * F u) atTop (𝓝 (F t)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : ∀ᶠ u in 𝓝 t, u ∈ U ∧ |F u-F t| < ε/2 := by
    have he := (hF.continuousAt (hU.mem_nhds ht)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    exact (hU.eventually_mem ht).and (he.mono fun _ h => by simpa only [Metric.mem_ball,Real.dist_eq] using h)
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp hh
  filter_upwards [timeWeight_eventually hδ t] with n hn
  let w := timeWeight n t
  have hw (u : Fin k → ℝ) : 0 ≤ w u := timeWeight_nonneg n t u
  have hmass : (∫ u, w u) = 1 := timeWeight_mass n t
  have hi : Integrable w := by
    by_contra h
    exact one_ne_zero (hmass.symm.trans (integral_undef h))
  let F₀ := U.piecewise F (fun _ => 0)
  have hm : Measurable F₀ :=
    hF.measurable_piecewise continuousOn_const hU.measurableSet
  have hme : AEStronglyMeasurable (fun u => w u * F u) volume := by
    refine (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable).congr (.of_forall fun u => ?_)
    change w u * F₀ u = w u * F u
    by_cases hu : w u = 0
    · simp only [hu,zero_mul]
    rw [show F₀ u = F u from piecewise_eq_of_mem _ _ _ (hnear (hn u hu)).1]
  have hbound (u : Fin k → ℝ) : ‖w u * F u‖ ≤ w u * (|F t| + ε/2) := by
    by_cases hu : w u = 0
    · simp only [hu,zero_mul,norm_zero,le_refl]
    rw [norm_mul,Real.norm_of_nonneg (hw u),Real.norm_eq_abs]
    have ha : |F u| ≤ |F t| + ε/2 := by
      have htri : |F u - F t + F t| ≤ |F u - F t| + |F t| := by
        simpa only [Real.norm_eq_abs] using norm_add_le (F u - F t) (F t)
      rw [sub_add_cancel] at htri
      linarith only [htri,(hnear (hn u hu)).2]
    exact mul_le_mul_of_nonneg_left ha (hw u)
  have hiF : Integrable (fun u => w u * F u) :=
    (hi.mul_const (|F t| + ε/2)).mono' hme (.of_forall hbound)
  change dist (∫ u, w u * F u) (F t) < ε
  rw [Real.dist_eq]
  calc
    _ = |∫ u, w u * (F u - F t)| := by
      simp_rw [mul_sub]
      rw [integral_sub hiF (hi.mul_const _),integral_mul_const,hmass,one_mul]
    _ ≤ ∫ u, w u * (ε/2) := abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ => abs_nonneg _) (hi.mul_const _) (.of_forall fun u => by
        change |w u * (F u - F t)| ≤ w u * (ε/2)
        rw [abs_mul,abs_of_nonneg (hw u)]
        by_cases hu : w u = 0
        · simp only [hu,zero_mul,le_refl]
        exact mul_le_mul_of_nonneg_left (hnear (hn u hu)).2.le (hw u)))
    _ < ε := by rw [integral_mul_const,hmass,one_mul]; exact half_lt_self hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord
end
