module

public import ONModel3D.StatisticalMechanics.Stiffness.Definition
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak convergence of probability laws with a uniform second moment. Integrals of
continuous functions with uniformly bounded second moments converge, and the
second moment of the limit has the same bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {l : Filter ι} [NeBot l] {P : ι → ProbabilityMeasure X} {Q : ProbabilityMeasure X} {F : X → ℝ}
  {B : ℝ}


theorem integral_sq_le_of_tendsto (h : Tendsto P l (𝓝 Q)) (hF : Continuous F)
    (hi : ∀ i, Integrable (fun x => F x ^ 2) (P i).toMeasure)
    (hB : ∀ i, ∫ x, F x ^ 2 ∂(P i).toMeasure ≤ B) :
    Integrable (fun x => F x ^ 2) Q.toMeasure ∧ ∫ x, F x ^ 2 ∂Q.toMeasure ≤ B := by
  let g (M : ℕ) : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min (F x ^ 2) M) (by fun_prop) M fun x => by
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_right _ _
  have hg (M : ℕ) : ∫ x, g M x ∂Q.toMeasure ≤ B :=
    le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (g M))
      (Eventually.of_forall fun i => (integral_mono ((g M).integrable _) (hi i)
        fun x => min_le_left _ _).trans (hB i))
  have hB0 : 0 ≤ B := (integral_nonneg fun x => le_min (sq_nonneg _) (Nat.cast_nonneg 0)).trans (hg 0)
  have hlim (x : X) : Tendsto (fun M => ENNReal.ofReal (g M x)) atTop (𝓝 (ENNReal.ofReal (F x ^ 2))) := by
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop ⌈F x ^ 2⌉₊] with M hM
    exact (min_eq_left (Nat.ceil_le.mp hM)).symm
  have hle : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂Q.toMeasure ≤ ENNReal.ofReal B := by
    calc _ = ∫⁻ x, liminf (fun M => ENNReal.ofReal (g M x)) atTop ∂Q.toMeasure :=
          lintegral_congr fun x => (hlim x).liminf_eq.symm
      _ ≤ liminf (fun M => ∫⁻ x, ENNReal.ofReal (g M x) ∂Q.toMeasure) atTop :=
          lintegral_liminf_le fun M => (g M).continuous.measurable.ennreal_ofReal
      _ ≤ _ := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨M, hM⟩ := hb.exists
          refine hM.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal ((g M).integrable _)
            (ae_of_all _ fun x => le_min (sq_nonneg _) (Nat.cast_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (hg M)
  have hint : Integrable (fun x => F x ^ 2) Q.toMeasure := by
    refine ⟨(hF.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hle

omit [NeBot l] in
theorem integrable_of_sq {μ : Measure X} [IsFiniteMeasure μ] (hF : Continuous F)
    (hi : Integrable (fun x => F x ^ 2) μ) : Integrable F μ :=
  ((integrable_const 1).add hi).mono' hF.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    change |F x| ≤ 1 + F x ^ 2
    nlinarith [sq_abs (F x), sq_nonneg (|F x| - 1)])

/-- Uniform second moments replace boundedness of the test. -/
theorem tendsto_integral_of_sq (h : Tendsto P l (𝓝 Q)) (hF : Continuous F)
    (hi : ∀ i, Integrable (fun x => F x ^ 2) (P i).toMeasure)
    (hB : ∀ i, ∫ x, F x ^ 2 ∂(P i).toMeasure ≤ B) :
    Tendsto (fun i => ∫ x, F x ∂(P i).toMeasure) l (𝓝 (∫ x, F x ∂Q.toMeasure)) := by
  obtain ⟨hiQ, hBQ⟩ := integral_sq_le_of_tendsto h hF hi hB
  have hB0 : 0 ≤ B := (integral_nonneg fun x => sq_nonneg _).trans hBQ
  let g (M : ℝ) (hM : 0 ≤ M) : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-M) (min (F x) M)) (by fun_prop) M fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hd {M : ℝ} (hM : 0 < M) (x : X) : |F x - g M hM.le x| ≤ F x ^ 2 / M := by
    change |F x - max (-M) (min (F x) M)| ≤ _
    rw [le_div_iff₀ hM]
    rcases le_total (F x) M with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total (-M) (F x) with h2 | h2
      · rw [max_eq_right h2, sub_self, abs_zero, zero_mul]
        positivity
      · rw [max_eq_left h2, abs_of_nonpos (by linarith)]
        nlinarith
    · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      nlinarith
  have key {M : ℝ} (hM : 0 < M) {μ : Measure X} [IsFiniteMeasure μ]
      (h1 : Integrable (fun x => F x ^ 2) μ) (h2 : ∫ x, F x ^ 2 ∂μ ≤ B) :
      |∫ x, F x ∂μ - ∫ x, g M hM.le x ∂μ| ≤ B / M := by
    rw [← integral_sub (integrable_of_sq hF h1) ((g M hM.le).integrable _)]
    refine (abs_integral_le_integral_abs).trans ((integral_mono
      ((integrable_of_sq hF h1).sub ((g M hM.le).integrable _)).abs (h1.div_const M)
      fun x => hd hM x).trans ?_)
    rw [integral_div]
    gcongr
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := 3 * (B + 1) / ε
  have hM : 0 < M := by positivity
  have hBM : B / M < ε / 3 := by
    rw [div_lt_iff₀ hM]
    simp only [M]
    field_simp
    linarith
  filter_upwards [Metric.tendsto_nhds.mp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (g M hM.le)) (ε / 3) (by positivity)] with i h3
  have h1 := key hM (hi i) (hB i)
  have h2 := key hM hiQ hBQ
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h3 ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
