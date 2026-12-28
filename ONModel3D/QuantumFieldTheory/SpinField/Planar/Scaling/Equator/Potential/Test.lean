module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Trace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Nonnegative smooth time tests recover the integral up to a fixed
endpoint. Subtracting the common upper bound makes every tested value
an upper bound for the full integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

/-- An interior approximation to a time window of length T. -/
def cutoff (T : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (n * s) * Real.smoothTransition (n * (T - s))

theorem cutoff_smooth (T : ℝ) (n : ℕ) : ContDiff ℝ 1 (cutoff T n) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem cutoff_range (T : ℝ) (n : ℕ) (s : ℝ) : cutoff T n s ∈ Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem cutoff_support (T : ℝ) (n : ℕ) : tsupport (cutoff T n) ⊆ Icc 0 T := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  apply And.intro
  · by_contra! h
    exact hs (by simp only [cutoff, Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h.le), zero_mul])
  · by_contra! h
    exact hs (by simp only [cutoff, Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr h.le)), mul_zero])

theorem cutoff_limit {T s : ℝ} (hs : s ∈ Ioo 0 T) :
    Tendsto (fun n => cutoff T n s) atTop (𝓝 1) := by
  have ha := tendsto_natCast_atTop_atTop.atTop_mul_const hs.1
  have hb := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hs.2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha.eventually_ge_atTop 1, hb.eventually_ge_atTop 1] with n hn hn'
  simp only [cutoff, Real.smoothTransition.one_of_one_le hn,
    Real.smoothTransition.one_of_one_le hn', one_mul]

def tested (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..T, cutoff T n s * f s

theorem tested_limit {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) :
    Tendsto (tested f T) atTop (𝓝 (∫ s in (0 : ℝ)..T, f s)) := by
  have hi : IntegrableOn f (Ioo 0 T) :=
    hf.1.mono_set Ioo_subset_Ioc_self
  simp only [show tested f T = fun n => ∫ s in (0 : ℝ)..T, cutoff T n s * f s from rfl,
    intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun s => ‖f s‖)
    (fun n => (cutoff_smooth T n).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    hi.norm ?_ ?_
  · intro n
    filter_upwards with s
    rw [norm_mul, Real.norm_of_nonneg (cutoff_range T n s).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_range T n s).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa only [one_mul] using (cutoff_limit hs).mul_const (f s)

theorem tested_sub_const {f : ℝ → ℝ} {T : ℝ} (hf : IntervalIntegrable f volume 0 T)
    (c : ℝ) (n : ℕ) :
    tested (fun s => f s - c) T n = tested f T n - (∫ s in (0 : ℝ)..T, cutoff T n s) * c := by
  have hc := (cutoff_smooth T n).continuous
  simp only [tested, mul_sub, intervalIntegral.integral_sub
    (hf.continuousOn_mul hc.continuousOn) ((hc.intervalIntegrable _ _).mul_const c),
    intervalIntegral.integral_mul_const]

theorem Trace.balance_le {f v : ℝ → ℝ} {C T : ℝ} (h : Trace f v C) (D : Delay)
    (hT : 0 ≤ T) (n : ℕ) :
    D.balance f v C T ≤ tested (fun s => D.signal f v s - C) T n := by
  have hi : IntervalIntegrable (fun s => D.signal f v s - C) volume 0 T :=
    (h.signal_integrable D 0 T).sub intervalIntegrable_const
  rw [Delay.balance, max_eq_left hT]
  refine intervalIntegral.integral_mono_on hT hi (hi.continuousOn_mul
    (cutoff_smooth T n).continuous.continuousOn) ?_
  intro s _
  exact le_mul_of_le_one_left (sub_nonpos.mpr (h.signal_le D s)) (cutoff_range T n s).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
