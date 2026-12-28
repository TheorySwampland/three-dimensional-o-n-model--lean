module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Motion

/-! Test the front angular measurement before removing the radial term.
The same small angle is used over the entire compact time window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {T ε : ℝ} {f v : ℝ → ℝ} {C : ℝ} {V : ℕ → ℝ → ℝ → ℝ} {t : ℕ → ℝ}

private theorem tested_close {a b : ℝ → ℝ} (hT : 0 < T) (n : ℕ)
    (hb : IntervalIntegrable b volume 0 T) (hm : StronglyMeasurable (fun s => a s - b s))
    (he : ∀ s ∈ Icc 0 T, ‖a s - b s‖ ≤ ε) :
    dist (tested a T n) (tested b T n) ≤ ε * T := by
  have hi : IntervalIntegrable (fun s => a s - b s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine Integrable.of_bound hm.aestronglyMeasurable ε ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact he _ (Ioc_subset_Icc_self hs)
  have ha : IntervalIntegrable a volume 0 T := by
    simpa only [Pi.add_def, sub_add_cancel] using hi.add hb
  have hc := (cutoff_smooth T n).continuous
  rw [dist_eq_norm, tested, tested, ← intervalIntegral.integral_sub
    (ha.continuousOn_mul hc.continuousOn) (hb.continuousOn_mul hc.continuousOn)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
  · intro s hs
    rw [uIoc_of_le hT.le] at hs
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (cutoff_range T n s).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_range T n s).2).trans
      (he _ (Ioc_subset_Icc_self hs))
  · rw [sub_zero, abs_of_pos hT]

/-- Aperture outside, realizing index inside. -/
abbrev angles : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

namespace Shoulder

/-- Half the loop after substituting the same-sign force. This retains
the measured two-radius table and the signed correction. -/
def motion (A : Shoulder) (V : ℕ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) (v : ℝ → ℝ)
    (z : ℕ × ℕ) (s : ℝ) : ℝ :=
  (A.delayAt 0 ⟨le_rfl, zero_le_two⟩).front V z.1 (t z.2) s + A.radial v s

theorem motion_limit (A : Shoulder) (h : Trace f v C) (hread : Reads V t f)
    (hv : ∀ k, Measurable (Function.uncurry (V k))) (hT : 0 < T) (n : ℕ) :
    Tendsto (fun z => tested (A.motion V t v z) T n) angles
      (𝓝 (tested (A.delay.signal f v) T n)) := by
  let L := A.delayAt 0 ⟨le_rfl, zero_le_two⟩
  have he (z : ℕ × ℕ) (s : ℝ) : A.motion V t v z s - A.delay.signal f v s =
      L.front V z.1 (t z.2) s - (f s + L.average f s) / 2 := by
    rw [motion, A.signal h, add_sub_add_right_eq_sub]
  have hm (z : ℕ × ℕ) : StronglyMeasurable (fun s => A.motion V t v z s - A.delay.signal f v s) := by
    simp_rw [he]
    exact (L.front_measurable hv z.1 _).sub
      ((h.continuous.add (L.continuous_average h.continuous)).div_const _).stronglyMeasurable
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [L.front_limit hv hread h.continuous (div_pos (half_pos hε) hT) T] with k hk
  filter_upwards [hk] with i hi
  refine lt_of_le_of_lt (tested_close hT n (h.signal_integrable A.delay _ _) (hm (k, i))
    (ε := ε / 2 / T) ?_) ?_
  · intro s hs
    rw [he]
    exact hi s hs
  · rw [div_mul_cancel₀ _ hT.ne']
    exact half_lt_self hε

end Shoulder

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
