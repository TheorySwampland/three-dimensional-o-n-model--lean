module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Rise
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Sandwich
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The one-site derivative of the marked kernel in infinite volume. It exists in
the classical sense at every positive amplitude, for every environment and
every nonnegative field, continuity/scalar-variance/potential.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory Function Set
open Directional (adjacent)
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open scoped Topology

variable {β s : ℝ} {a : Site → ℝ} {Λ : Finset Site} {x y : Site} {t u : ℝ}

theorem force_update (β s : ℝ) (a : Site → ℝ) (x : Site) (t : ℝ) :
    force β s (update a x t) x =
      ∫ ω, torque β s a x ω ∂(Frozen.law β s (update a x t)).toMeasure := by
  rw [force_eq, torque_update]

theorem continuousOn_climb (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    ContinuousOn (climb β s a x y) (Ioi 0) := by
  have h1 : ContinuousOn (rise β s a x y) (Ioi 0) :=
    (continuousOn_kernel hβ hs ha x y x).div continuousOn_id fun t ht => ne_of_gt ht
  have h2 : ContinuousOn (fun t => force β s (update a x t) x) (Ioi 0) := by
    simp only [force_update]
    exact (continuousOn_law hβ ha s x (continuous_torque β s a x)).mono Ioi_subset_Ici_self
  exact (continuousOn_const.add (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
    continuousOn_kernel hβ hs ha k y x))).sub (h1.mul h2)

/-- The marked expansion of the infinite volume between two positive amplitudes. -/
theorem rise_integral (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hu : 0 < u) (hut : u ≤ t)
    (x y : Site) : rise β s a x y t - rise β s a x y u = ∫ r in u..t, climb β s a x y r := by
  have hn (r : ℝ) (hr : 0 < r) := update_nonneg (x := x) ha hr.le
  let G (n : ℕ) (r : ℝ) : ℝ := (if x = y then 1 else 0) +
    β * ∑ k ∈ adjacent x, boxKernel β s (box n) (update a x r) k y -
      boxKernel β s (box n) (update a x r) x y / r *
        plusBox β s (update a x r) (box n) (torque β s a x)
  have hle (r : ℝ) (hr : r ∈ Ioc u t) (z : Site) : update a x r z ≤ a z + t := by
    by_cases hz : z = x
    · subst hz
      rw [update_self]
      exact hr.2.trans (le_add_of_nonneg_left (ha z))
    · rw [update_of_ne hz]
      exact le_add_of_nonneg_right (hu.le.trans hut)
  have hk (n : ℕ) (r : ℝ) (hr : r ∈ Ioc u t) (z : Site) :
      |boxKernel β s (box n) (update a x r) z y| ≤ (a z + t) * (a y + t) := by
    have hr0 := hu.trans hr.1
    rw [abs_of_nonneg (boxKernel_nonneg hβ s _ _ z y)]
    exact (boxKernel_le_mul hβ hs (hn r hr0) _ z y).trans (mul_le_mul (hle r hr z) (hle r hr y)
      (hn r hr0 y) (add_nonneg (ha z) (hu.le.trans hut)))
  have hT (n : ℕ) (r : ℝ) (hr : r ∈ Ioc u t) :
      |plusBox β s (update a x r) (box n) (torque β s a x)| ≤ s + β * ∑ z ∈ adjacent x, a z :=
    plusBox_abs_le (abs_torque_le hβ hs ha x)
  let B : ℝ := 1 + β * ∑ k ∈ adjacent x, (a k + t) * (a y + t) +
    (a x + t) * (a y + t) / u * (s + β * ∑ z ∈ adjacent x, a z)
  have hB (n : ℕ) (r : ℝ) (hr : r ∈ Ioc u t) : ‖G n r‖ ≤ B := by
    have hr0 := hu.trans hr.1
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · split_ifs <;> simp
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => hk n r hr k)) hβ
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hr0]
      have h0 : 0 ≤ (a x + t) * (a y + t) := (abs_nonneg _).trans (hk n r hr x)
      exact mul_le_mul (div_le_div₀ h0 (hk n r hr x) hu hr.1.le) (hT n r hr) (abs_nonneg _)
        (div_nonneg h0 hu.le)
  have hlim (r : ℝ) (hr : r ∈ Ioc u t) : Tendsto (fun n => G n r) atTop
      (𝓝 (climb β s a x y r)) := by
    have hr0 := hu.trans hr.1
    have h1 (z : Site) := (tendsto_boxKernel hβ hs (hn r hr0) z y).comp tendsto_box
    have h2 := (tendsto_plusBox hβ (hn r hr0) s (continuous_torque β s a x)).comp tendsto_box
    rw [← force_update] at h2
    exact (tendsto_const_nhds.add ((tendsto_finsetSum _ fun k _ => h1 k).const_mul β)).sub
      (((h1 x).div_const r).mul h2)
  have hmeas (n : ℕ) : AEStronglyMeasurable (G n) (volume.restrict (uIoc u t)) := by
    have h1 (z : Site) : Continuous fun r : ℝ => boxKernel β s (box n) (update a x r) z y :=
      (continuous_boxKernel β (box n) z y).comp
        (continuous_const.prodMk (continuous_const.update x continuous_id))
    have hc : Continuous fun r : ℝ => update a x r := continuous_const.update x continuous_id
    have h2 : Measurable fun r : ℝ => plusBox β s (update a x r) (box n) (torque β s a x) :=
      Frozen.measurable_plus
        (fun d => (continuous_const.mul (((continuous_apply d.1).comp hc).mul
          ((continuous_apply (target d)).comp hc))).measurable)
        (fun z => (continuous_const.mul ((continuous_apply z).comp hc)).measurable) (box n) _
    exact (((measurable_const.add ((continuous_finsetSum _ fun k _ => h1 k).measurable.const_mul β)).sub
      (((h1 x).measurable.div measurable_id).mul h2))).aestronglyMeasurable
  have hint := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := atTop) (F := G) (f := climb β s a x y) (a := u) (b := t) (fun _ => B)
    (Eventually.of_forall hmeas)
    (Eventually.of_forall fun n => Eventually.of_forall fun r hr => hB n r (by rwa [uIoc_of_le hut] at hr))
    intervalIntegrable_const
    (Eventually.of_forall fun r hr => hlim r (by rwa [uIoc_of_le hut] at hr))
  have hleft : Tendsto (fun n => boxKernel β s (box n) (update a x t) x y / t -
      boxKernel β s (box n) (update a x u) x y / u) atTop
        (𝓝 (rise β s a x y t - rise β s a x y u)) :=
    (((tendsto_boxKernel hβ hs (hn t (hu.trans_le hut)) x y).comp tendsto_box).div_const t).sub
      (((tendsto_boxKernel hβ hs (hn u hu) x y).comp tendsto_box).div_const u)
  refine tendsto_nhds_unique hleft (hint.congr' ?_)
  filter_upwards [tendsto_box.eventually (eventually_ge_atTop {x, y})] with n hΛ
  exact (boxKernel_integral hβ ha (hΛ (by simp)) (hΛ (by simp)) hu hut).symm

/-- The one-site derivative of the marked kernel. -/
theorem hasDerivAt_rise (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hx : 0 < a x) (y : Site) :
    HasDerivAt (fun t => kernel β s (update a x t) x y / t)
      ((if x = y then 1 else 0) + β * ∑ k ∈ adjacent x, kernel β s a k y -
        kernel β s a x y / a x * force β s a x) (a x) := by
  have hc := continuousOn_climb hβ hs ha x y
  have hx2 : 0 < a x / 2 := half_pos hx
  have hi : IntervalIntegrable (climb β s a x y) volume (a x / 2) (a x) := by
    refine (hc.mono fun r hr => ?_).intervalIntegrable
    rw [uIcc_of_le (half_le_self hx.le)] at hr
    exact hx2.trans_le hr.1
  have h1 := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi (a x) hx) (hc.continuousAt (Ioi_mem_nhds hx))
  have h2 : climb β s a x y (a x) = (if x = y then 1 else 0) +
      β * ∑ k ∈ adjacent x, kernel β s a k y - kernel β s a x y / a x * force β s a x := by
    simp only [climb, rise, update_eq_self]
  rw [h2] at h1
  refine (h1.add_const (rise β s a x y (a x / 2))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (half_lt_self hx)] with t ht
  rw [← rise_integral hβ hs ha hx2 ht.le x y, sub_add_cancel]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
