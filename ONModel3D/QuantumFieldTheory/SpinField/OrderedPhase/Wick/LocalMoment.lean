module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMoment

/-! Local moments of a bounded vector test in a field limit. Translating
the center and dilating the support to the unit ball leaves only the
zeroth derivative in the sampling estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β ε M : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ → Scale} {μ : FieldLaw N}

/-- Every even moment of a test supported in a small ball has the scaling of the
free field, with a constant depending only on the degree. -/
def HasLocalMoment (μ : FieldLaw N) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (x : Point 2) (ε M : ℝ), 0 < ε → 0 ≤ M → ∀ f : SpinTest N,
    (∀ y, ‖f y‖ ≤ M) → (∀ y, ε < ‖y-x‖ → f y = 0) →
    (∫ ω, (ω f)^(2*m) ∂μ.toMeasure) ≤ C * (ε^5 * M^2)^m

private def rescaleTest (hε : 0 < ε) (f : SpinTest N) : SpinTest N :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε.ne') : Point 2 ≃L[ℝ] Point 2) f

private theorem rescaleTest_apply (hε : 0 < ε) (f : SpinTest N) (y : Point 2) :
    rescaleTest hε f y = f (ε • y) := rfl

private theorem sampleSeminorm_rescale (hε : 0 < ε) (hM : 0 ≤ M)
    (f : SpinTest N) (hf : ∀ y, ‖f y‖ ≤ M) (hs : ∀ y, ε < ‖y‖ → f y = 0) :
    sampleSeminorm N (rescaleTest hε f) ≤ 2 * M := by
  have hb (k : ℕ) : SchwartzMap.seminorm ℝ k 0 (rescaleTest hε f) ≤ M := by
    apply SchwartzMap.seminorm_le_bound ℝ k 0 _ hM
    intro y
    rw [norm_iteratedFDeriv_zero,rescaleTest_apply]
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans (hf _)
    · have hlarge : ε < ‖ε • y‖ := by
        rw [norm_smul,Real.norm_of_nonneg hε.le]
        exact lt_mul_of_one_lt_right hε hy
      rwa [hs _ hlarge,norm_zero,mul_zero]
  rw [sampleSeminorm,add_apply,two_mul]
  exact add_le_add (hb 0) (hb 4)

private def rescale (hε : 0 < ε) (r : Scale) : Scale := ⟨ε * r.val,mul_pos hε r.property⟩

private theorem fluctuation_rescale (hε : 0 < ε) (v : SpinSpace N) (r : Scale)
    (σ : SpinConfiguration N) (f : SpinTest N) :
    fluctuation v r σ f = ε ^ ((5 : ℝ)/2) *
      fluctuation v (rescale hε r) σ (rescaleTest hε f) := by
  have hp (x : Site) : ε • samplePoint (rescale hε r) x = samplePoint r x := by
    funext i
    change ε * ((x i : ℝ) / (ε * r.val)) = (x i : ℝ) / r.val
    field_simp
  have ha : ε ^ ((5 : ℝ)/2) * (rescale hε r).val ^ (-(5 : ℝ)/2) =
      r.val ^ (-(5 : ℝ)/2) := by
    rw [rescale,Real.mul_rpow hε.le r.property.le,← mul_assoc,← Real.rpow_add hε,
      show (5 : ℝ)/2 + -5/2 = 0 by norm_num,Real.rpow_zero,one_mul]
  have ht := ((isFluctuation v (rescale hε r)).2 σ (rescaleTest hε f)).mul_left
    (ε ^ ((5 : ℝ)/2))
  rw [← ((isFluctuation v r).2 σ f).tsum_eq,← ht.tsum_eq]
  apply tsum_congr
  intro x
  change r.val ^ (-(5 : ℝ)/2) * ⟪f (samplePoint r x),(σ x).val - v⟫_ℝ =
    ε ^ ((5 : ℝ)/2) * ((rescale hε r).val ^ (-(5 : ℝ)/2) *
      ⟪rescaleTest hε f (samplePoint (rescale hε r) x),(σ x).val - v⟫_ℝ)
  rw [rescaleTest_apply,hp,← mul_assoc,ha]

theorem exists_local_even_bound (he : InfraredControl β ν) (hβ : 0 < β)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point 2) (ε M : ℝ), 0 < ε → 0 ≤ M → ∀ f : SpinTest N,
      (∀ y, ‖f y‖ ≤ M) → (∀ y, ε < ‖y-x‖ → f y = 0) →
      (∫ ω, (ω f)^(2*m) ∂μ.toMeasure) ≤ C * (ε^5 * M^2)^m := by
  obtain ⟨D,hD,H⟩ := exists_fluctuation_even_bound_of_infrared hβ
  let A := ((2*m).factorial : ℝ) * Real.exp (1/2) * D^m
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * 2^(2*m),by positivity,?_⟩
  intro x ε M hε hM f hf hs
  let g := spatialShift x f
  have hg : sampleSeminorm N (rescaleTest hε g) ≤ 2 * M := by
    apply sampleSeminorm_rescale hε hM
    · intro y
      simp only [g,spatialShift_apply]
      exact hf _
    · intro y hy
      simp only [g,spatialShift_apply]
      exact hs _ (by rwa [add_sub_cancel_right])
  have ht := (hl.2 (2*m) (fun _ => spatialShift x f)).2.2
  rw [mixedMoment_spatialShift he hβ rfl hR hl x (fun _ : Fin (2*m) => f)] at ht
  simp only [mixedMoment_fluctuation] at ht
  simp only [mixedMoment,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ht
  apply le_of_tendsto ht
  filter_upwards [hR.eventually (eventually_ge_atTop (⟨1/ε,one_div_pos.mpr hε⟩ : Scale))] with n hn
  have hr : 1 ≤ (rescale hε (R n)).val := by
    change 1 ≤ ε * (R n).val
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hn
  have hb := H he rfl hr (rescaleTest hε g) m
  have hp : (ε ^ ((5 : ℝ)/2)) ^ 2 = ε ^ 5 := by
    rw [← Real.rpow_mul_natCast hε.le,
      show (5 : ℝ)/2 * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  calc
    _ = (ε^5)^m * ∫ σ, (fluctuation (magnetization ν) (rescale hε (R n)) σ
          (rescaleTest hε g))^(2*m) ∂ν.toMeasure := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with σ
      rw [fluctuation_rescale hε,mul_pow,pow_mul _ 2 m,hp]
    _ ≤ (ε^5)^m * (A * (2*M)^(2*m)) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (apply_nonneg _ _) hg _) hA.le)) (by positivity)
    _ = _ := by rw [mul_pow 2 M,mul_pow (ε^5),pow_mul M]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
