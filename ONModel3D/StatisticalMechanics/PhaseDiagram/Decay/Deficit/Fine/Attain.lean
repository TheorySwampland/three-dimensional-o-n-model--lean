module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Dual

/-! A measurable dual test attaining the moment norm. The normalization is
performed separately at each tuple of row indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open MeasureTheory Cumulant

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {q : ℕ} {F : Ω → ℝ}

/-- Root of the absolute moment. -/
def root (μ : Measure Ω) (q : ℕ) (F : Ω → ℝ) : ℝ :=
  (∫ ω, |F ω| ^ q ∂μ) ^ (1/(q:ℝ))

omit [IsProbabilityMeasure μ] in
theorem root_nonneg (μ : Measure Ω) (q : ℕ) (F : Ω → ℝ) : 0 ≤ root μ q F :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

omit [IsProbabilityMeasure μ] in
theorem root_pow (μ : Measure Ω) (hq : 1 ≤ q) (F : Ω → ℝ) :
    root μ q F ^ q = ∫ ω, |F ω|^q ∂μ := by
  rw [root,one_div,Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) (by omega)]

omit [IsProbabilityMeasure μ] in
theorem attain (hq : 2 ≤ q) (ht : Tame F) :
    ∃ Z, (∀ E : MeasurableSpace Ω, Measurable[E] F → Measurable[E] Z) ∧ Dual μ q Z ∧ root μ q F = ∫ ω, Z ω * F ω ∂μ := by
  let m := root μ q F
  rcases (root_nonneg μ q F).eq_or_lt with h|h
  · refine ⟨fun _ => 0,(fun _ _ => measurable_const),⟨hq,.const _,fun _ => 0,.const _,?_,?_⟩,?_⟩
    · simp [zero_pow (by omega : q ≠ 0)]
    · simp [zero_pow (by omega : q-1 ≠ 0)]
    simp [← h]
  let Y (ω : Ω) := F ω / m
  have htY : Tame Y := by
    simp only [Y, div_eq_mul_inv]
    exact ht.mul (.const _)
  have hy : ∫ ω, |Y ω|^q ∂μ = 1 := by
    simp only [Y,abs_div,abs_of_pos (show 0 < m from h),div_pow,integral_div]
    have e : (∫ ω, |F ω|^q ∂μ) = m^q := (root_pow μ (by omega) F).symm
    rw [e,div_self (pow_pos h _).ne']
  let Z (ω : Ω) := Y ω * |Y ω|^(q-2)
  have he (ω : Ω) : |Z ω| = |Y ω|^(q-1) := by
    unfold Z
    rw [abs_mul,abs_pow,abs_abs,← pow_succ',show q-2+1=q-1 by omega]
  refine ⟨Z,(fun E hm => (hm.div_const m).mul ((hm.div_const m).abs.pow_const _)),⟨hq,htY.mul (htY.abs.pow _),Y,htY,hy.le,he⟩,?_⟩
  have hw (ω : Ω) : Z ω * F ω = m * |Y ω|^q := by
    have e : F ω = Y ω * m := (div_mul_cancel₀ _ h.ne').symm
    unfold Z
    rw [e,show |Y ω|^q = |Y ω|^(q-2) * |Y ω|^2 by rw [← pow_add, Nat.sub_add_cancel hq],sq_abs]
    ring
  simp only [hw,integral_const_mul,hy,mul_one]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
