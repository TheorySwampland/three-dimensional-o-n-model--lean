module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Secant

/-! Passing a common bound for the signed secant integrals to the
whole positive time axis. The bound may depend on the field. On each
fixed interval it is needed only along a cofinal set of secants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total

open Filter MeasureTheory Set
open scoped Topology ENNReal

theorem slope_bound {ρ : Measure ℝ} [IsFiniteMeasure ρ] {B : ℝ}
    {f : ℕ → ℝ → ℝ} {e : ℕ → ℝ}
    (hc : ∀ n, Continuous (f n)) (hi : ∀ n, Integrable (f n) ρ)
    (hm : Monotone f) (hl : ∀ n u, -e n ≤ f n u) (he : Tendsto e atTop (𝓝 0))
    (hb : ∃ᶠ n in atTop, ∫ u, f n u ∂ρ ≤ B) :
    (∫⁻ u, ⨆ n, ENNReal.ofReal (f n u) ∂ρ) ≤ ENNReal.ofReal B := by
  have hlim : Tendsto (fun n => ENNReal.ofReal (B + ρ.real univ * |e n|))
      atTop (𝓝 (ENNReal.ofReal B)) := by
    apply (ENNReal.continuous_ofReal.tendsto B).comp
    simpa only [abs_zero, mul_zero, add_zero] using
      (he.abs.const_mul (ρ.real univ)).const_add B
  have hmono : Monotone (fun n u => ENNReal.ofReal (f n u)) :=
    fun _ _ h u => ENNReal.ofReal_le_ofReal (hm h u)
  rw [lintegral_iSup (fun n => (hc n).measurable.ennreal_ofReal) hmono]
  refine iSup_le fun m => ?_
  by_contra! h
  obtain ⟨n, hn, hmn, hs⟩ :=
    (hb.and_eventually ((eventually_ge_atTop m).and (hlim.eventually_lt_const h))).exists
  have hnn (u : ℝ) : 0 ≤ f n u + |e n| := by
    linarith only [hl n u, le_abs_self (e n)]
  apply hs.not_ge
  refine (lintegral_mono fun u =>
    ENNReal.ofReal_le_ofReal ((hm hmn u).trans (le_add_of_nonneg_right (abs_nonneg (e n))))).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun u => f n u + |e n|) ((hi n).add (integrable_const _)) (.of_forall hnn),
    integral_add (hi n) (integrable_const _), integral_const, smul_eq_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add hn le_rfl)

theorem total_bound {f : ℝ → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞}
    (h : ∀ N : ℕ, ∫⁻ s in Ioc (0 : ℝ) N, f s ≤ B) :
    ∫⁻ s in Ioi (0 : ℝ), f s ≤ B := by
  let g (n : ℕ) := (Ioc (0 : ℝ) n).indicator f
  have hm (n : ℕ) : Measurable (g n) := hf.indicator measurableSet_Ioc
  have ho : Monotone g := by
    intro n m hnm s
    by_cases hs : s ∈ Ioc (0 : ℝ) n
    · have hs' : s ∈ Ioc (0 : ℝ) m := ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hnm)⟩
      simp only [g, indicator_of_mem hs, indicator_of_mem hs', le_refl]
    · simp only [g, indicator_of_notMem hs, zero_le]
  rw [← lintegral_indicator measurableSet_Ioi]
  refine le_trans (b := ∫⁻ s, ⨆ n, g n s) (lintegral_mono fun s => ?_) ?_
  · by_cases hs : s ∈ Ioi (0 : ℝ)
    · obtain ⟨n, hn⟩ := exists_nat_gt s
      refine le_iSup_of_le n ?_
      have hs' : s ∈ Ioc (0 : ℝ) n := ⟨hs, hn.le⟩
      simp only [g, indicator_of_mem hs, indicator_of_mem hs', le_refl]
    · simp only [indicator_of_notMem hs, zero_le]
  · rw [lintegral_iSup hm ho]
    exact iSup_le fun n => (lintegral_indicator measurableSet_Ioc f).le.trans (h n)

open Critical NonGaussian Orbit Potential

theorem remaining_le {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {δ : FieldLaw 2 → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (H : Secant ν S p δ) {P : FieldLaw 2} (hP : P ∈ clusterLaws ν S p) {B : ℝ}
    (hb : ∀ N : ℕ, ∃ᶠ n in atTop, ∫ u in Ioc (0 : ℝ) N, H.field n (timeAct p u P) ≤ B) :
    remaining (timeAct p) (slope H.field) P ≤ ENNReal.ofReal B := by
  have hs (u : ℝ) := timeAct_mem hν hS hp hP u
  have hL : LowerSemicontinuous (fun u => slope H.field (timeAct p u P)) :=
    lower_orbit (fun _ hQ => timeAct_mem hν hS hp hQ)
      (fun _ hQ => continuous_timeAct hν hS hp hQ) (H.lowerSemicontinuousOn hν hS hp) hP
  have hc (n : ℕ) : Continuous (fun u => H.field n (timeAct p u P)) :=
    (H.continuous_field hν hS hp n).comp_continuous (continuous_timeAct hν hS hp hP) hs
  refine total_bound hL.measurable fun N => ?_
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) N)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact slope_bound hc (fun n => (hc n).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun _ _ hj u => H.order _ (hs u) hj) (fun n u => H.bound (hs u) n) H.small (hb N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total
