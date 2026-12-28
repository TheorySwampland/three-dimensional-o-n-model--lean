module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Semicontinuity.Basic

/-! Integrable nonnegative deficits at either end of a continuous
orbit, as in `xy-cft/reheat/orbit.md` (4). A positive value at one
time of a limiting orbit would force a positive integral on a fixed
interval. Truncation from above avoids any uniform pointwise bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Filter MeasureTheory Set
open scoped Topology

variable {s : ℕ → ℝ} {f g : ℝ → ℝ}

theorem shifted_integral_zero (hf : Integrable f)
    (hs : Tendsto (fun i => |s i|) atTop atTop) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => ∫ t in a..b, f (s i + t)) atTop (𝓝 0) := by
  let A (i : ℕ) := Ioc (s i + a) (s i + b)
  have hn (t : ℝ) : ∀ᶠ i in atTop, t ∉ A i := by
    filter_upwards [hs.eventually_gt_atTop (max (t - a) (b - t))] with i hi h
    exact hi.not_ge (abs_le.mpr ⟨by linarith only [h.2, le_max_right (t-a) (b-t)],
      by linarith only [h.1, le_max_left (t-a) (b-t)]⟩)
  have ht : Tendsto (fun i => ∫ t, (A i).indicator f t) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
      (fun _ => hf.aestronglyMeasurable.indicator measurableSet_Ioc) hf.norm
      (fun _ => ae_of_all _ fun _ => norm_indicator_le_norm_self _ _)
      (ae_of_all _ fun t => tendsto_const_nhds.congr'
        ((hn t).mono fun _ h => (indicator_of_notMem h f).symm))
  rw [integral_zero] at ht
  refine ht.congr fun i => ?_
  rw [intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_of_le (show s i + a ≤ s i + b by gcongr),
    integral_indicator (show MeasurableSet (A i) from measurableSet_Ioc)]

/-- The hypothesis on the limiting deficit is only a lower limit
inequality at each fixed real time. -/
theorem deficit_zero (hf : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (hs : Tendsto (fun i => |s i|) atTop atTop)
    (hg : LowerSemicontinuous g) (hp : ∀ t, 0 ≤ g t)
    (hl : ∀ t c : ℝ, c < g t → ∀ᶠ i in atTop, c < f (s i + t)) (t : ℝ) : g t = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (hp t)
  obtain ⟨c, hc, hct⟩ := exists_between h
  obtain ⟨l, r, ⟨hlt, htr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hg t c hct)
  obtain ⟨a, hla, hat⟩ := exists_between hlt
  obtain ⟨b, htb, hbr⟩ := exists_between htr
  have hab := hat.trans htb
  let F (i : ℕ) (x : ℝ) := min c (f (s i + x))
  have hi (i : ℕ) : IntervalIntegrable (fun x => f (s i + x)) volume a b := by
    have he : IntervalIntegrable f volume (a + s i) (b + s i) := hf.intervalIntegrable
    simpa only [add_sub_cancel_right] using he.comp_add_left (s i)
  have hF (i : ℕ) : IntervalIntegrable (F i) volume a b := by
    have hconst : IntervalIntegrable (fun _ => c) volume a b := intervalIntegrable_const
    exact intervalIntegrable_iff.mpr (hconst.def'.integrable.inf (hi i).def'.integrable)
  have ht : Tendsto (fun i => ∫ x in a..b, F i x) atTop (𝓝 (∫ _ in a..b, c)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => c)
      (Eventually.of_forall fun i => (hF i).def'.aestronglyMeasurable)
      (Eventually.of_forall fun i => ae_of_all _ fun x _ => ?_) intervalIntegrable_const
      (ae_of_all _ fun x hx => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F i x from le_min hc.le (hn _))]
      exact min_le_left _ _
    · rw [uIoc_of_le hab.le] at hx
      have he : c < g x := hsub ⟨hla.trans hx.1, hx.2.trans_lt hbr⟩
      exact tendsto_const_nhds.congr' ((hl x c he).mono fun i h => (min_eq_left h.le).symm)
  have he := le_of_tendsto_of_tendsto' ht (shifted_integral_zero hf hs hab.le)
    (fun i => intervalIntegral.integral_mono_on hab.le (hF i) (hi i) fun _ _ => min_le_right _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  exact (mul_pos (sub_pos.mpr hab) hc).not_ge he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
