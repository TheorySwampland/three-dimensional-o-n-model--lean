module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Compare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Polynomial

/-! A single polynomial test of the tube times suffices for the reflection bound
with the actual reciprocal weights. The product chain law supplies the mean and its
variance, without conditioning the circle times on one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law

open Finset MeasureTheory Filter
open Polynomial
open scoped Classical ENNReal Topology

variable {k J : ℕ} {κ B C ε η : ℝ} {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω}
  [IsFiniteMeasure m] {Y Y' : Ω → Fin k → ℝ}

/-- The polynomial reflection estimate on a finite measure. -/
structure Lower (C η : ℝ) (m : Measure Ω) (Y Y' : Ω → Fin k → ℝ)
    (P : MvPolynomial (Fin k) ℝ) : Prop where
  integrable : Integrable (fun ω => MvPolynomial.eval (Y ω) P * MvPolynomial.eval (Y' ω) P) m
  lower : (∫ y, MvPolynomial.eval y P ∂chain k) ^ 2 * C ≤
    ∫ ω, MvPolynomial.eval (Y ω) P * MvPolynomial.eval (Y' ω) P ∂m + η

omit [IsFiniteMeasure m] in
theorem square_triangle {A B F : Ω → ℝ}
    (ha : Integrable (fun ω => (A ω - B ω) ^ 2) m ∧ ∫ ω, (A ω - B ω) ^ 2 ∂m ≤ η)
    (hb : Integrable (fun ω => (B ω - F ω) ^ 2) m ∧ ∫ ω, (B ω - F ω) ^ 2 ∂m ≤ η)
    (hc : Measurable A) (hd : Measurable F) :
    Integrable (fun ω => (A ω - F ω) ^ 2) m ∧ ∫ ω, (A ω - F ω) ^ 2 ∂m ≤ 4 * η := by
  have he (ω) : (A ω - F ω) ^ 2 ≤ 2 * ((A ω - B ω) ^ 2 + (B ω - F ω) ^ 2) := by
    nlinarith [sq_nonneg (A ω - 2 * B ω + F ω)]
  have h1 := (ha.1.add hb.1).const_mul 2
  have h2 : Integrable (fun ω => (A ω - F ω) ^ 2) m := by
    refine h1.mono' ((hc.sub hd).pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he ω
  refine ⟨h2, (integral_mono h2 h1 he).trans ?_⟩
  rw [integral_const_mul, integral_add' ha.1 hb.1]
  linarith [ha.2, hb.2]

omit [IsFiniteMeasure m] in
theorem test_bounded (p : ℝ[X]) (hk : 0 < k) (hκ : 0 < κ) (hY : Sample B J m Y)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc 0 κ⁻¹, |p.eval t| ≤ M) :
    ∀ᵐ ω ∂m, |p.eval (weight κ (Y ω))| ≤ M :=
  hY.half.mono fun _ hω => hM _ ⟨(weight_mem hk hκ hω).1.le, (weight_mem hk hκ hω).2⟩

theorem test_product (p : ℝ[X]) (hk : 0 < k) (hκ : 0 < κ)
    (hY : Sample B J m Y) (hY' : Sample B J m Y') :
    Integrable (fun ω => p.eval (weight κ (Y ω)) * p.eval (weight κ (Y' ω))) m := by
  obtain ⟨M, h0, hM⟩ := test_bound p κ
  have hm := p.continuous.measurable.comp (measurable_weight κ hY.meas)
  have hm' := p.continuous.measurable.comp (measurable_weight κ hY'.meas)
  refine Integrable.of_bound (hm.mul hm').aestronglyMeasurable (M * M) ?_
  filter_upwards [test_bounded p hk hκ hY hM, test_bounded p hk hκ hY' hM] with ω hω hω'
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hω hω' (abs_nonneg _) h0

theorem choose_error (B C M : ℝ) (hε : 0 < ε) : ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
    (δ + M ^ 2 / δ * (4 * η)) * C + (B * δ + (1 + M ^ 2 / δ) * (η + η)) ≤ ε / 2 := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * C + B * δ < ε / 2 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((show Continuous (fun δ => δ * C + B * δ) by fun_prop).continuousAt
        (gt_mem_nhds (by simpa using half_pos hε)))
  obtain ⟨δ, hd, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (δ + M ^ 2 / δ * (4 * η)) * C + (B * δ + (1 + M ^ 2 / δ) * (η + η)) ≤ ε / 2 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((show Continuous (fun η => (δ + M ^ 2 / δ * (4 * η)) * C +
        (B * δ + (1 + M ^ 2 / δ) * (η + η))) by fun_prop).continuousAt
          (ge_mem_nhds (by simpa using hd)))
  obtain ⟨η, he, hη⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ⟨δ, η, hδ, hη, he⟩

omit [IsFiniteMeasure m] in
theorem Sample.mono {L : ℕ} (h : Sample B J m Y) (hL : L ≤ J) : Sample B L m Y :=
  ⟨h.meas, fun i => (h.growth i).mono hL⟩

/-- The polynomial needed on the finite graph depends only on the comparison constants
and the requested accuracy. -/
theorem exists_test (p : ℝ[X]) (hκ : 0 < κ) (hB : 2 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ (k J : ℕ) (P : MvPolynomial (Fin k) ℝ), 0 < k ∧ 1 ≤ J ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (m : Measure Ω) [IsFiniteMeasure m]
        (Y Y' : Ω → Fin k → ℝ), m.real Set.univ ≤ B → Sample B J m Y → Sample B J m Y' →
          Lower C (ε / 2) m Y Y' P →
            p.eval (Weight.level κ) ^ 2 * C - ε ≤
              ∫ ω, p.eval (weight κ (Y ω)) * p.eval (weight κ (Y' ω)) ∂m := by
  obtain ⟨M, _, hM⟩ := test_bound p κ
  obtain ⟨δ, η, hδ, hη, hsmall⟩ := choose_error B C M hε
  have h1 : Tendsto (fun k : ℕ => modulus p κ⁻¹ ^ 2 * (κ⁻¹ ^ 2 / k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_natCast_atTop_atTop.const_div_atTop (κ⁻¹ ^ 2)).const_mul (modulus p κ⁻¹ ^ 2)
  obtain ⟨k, hv, hk⟩ := ((h1.eventually (ge_mem_nhds hη)).and (eventually_gt_atTop 0)).exists
  obtain ⟨P, J, hP⟩ := uniform_test p hκ (by linarith : 0 < B) hη
  have h2 := variance_test p hk hκ
  let A (x : Fin k → ℝ) := p.eval (applyAvg P x)
  let U (x : Fin k → ℝ) := p.eval (weight κ x)
  have h3 := square_triangle (A := A) (B := U) (F := fun _ => p.eval (Weight.level κ))
    (hP k hk _ _ _ (sample_chain hB k J)) ⟨h2.1, h2.2.trans hv⟩
    (p.continuous.measurable.comp (measurable_applyAvg P (sample_chain hB k J).meas)) measurable_const
  have h4 := mul_le_mul_of_nonneg_right
    (compare_mean hδ (test_integrable k p P) (hM _ (level_mem hκ)) h3) hC
  refine ⟨k, max 1 J, test k p P, hk, le_max_left _ _, fun Ω _ m _ Y Y' hm hy hy' hl => ?_⟩
  obtain ⟨hi, hl⟩ := hl
  simp only [eval_test] at hi hl
  have h5 := compare_product (A := fun ω => A (Y ω)) (A' := fun ω => A (Y' ω))
    (U := fun ω => U (Y ω)) (U' := fun ω => U (Y' ω)) hδ hi (test_product p hk hκ hy hy')
    (test_bounded p hk hκ hy hM) (test_bounded p hk hκ hy' hM)
    (hP k hk _ _ _ (hy.mono (le_max_right _ _))) (hP k hk _ _ _ (hy'.mono (le_max_right _ _)))
  dsimp only [A, U] at h5
  linarith [mul_le_mul_of_nonneg_right hm hδ.le]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law
end
