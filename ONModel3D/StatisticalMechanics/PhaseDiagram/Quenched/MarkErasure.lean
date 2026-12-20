module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.GibbsTilt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Isolation

/-! Mark erasure in the lower pressure comparison of continuity/quenched.md,
lines 29–33. The isolated terms reduce to their boundary log weights.
Only nonempty marks which are not isolated incur a loss. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory
open scoped Classical

variable {N : ℕ+} (P : Perturbation N) {β B : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {Λ I U : Finset Site} {D : Site → Finset Site} {ω : Site → Option (Fin 3)}

theorem mark_erasure_le (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hΛ : (0 : Site) ∈ Λ)
    (hI : ∀ a ∈ I, ∀ c ∈ I, a ≠ c → ∀ x ∈ neighborhood Λ, ∀ y ∈ neighborhood Λ,
      a + x ≠ c + y)
    (hIeq : I = U.filter (Isolated D ω)) (hB : ∀ j v, |P.mark j v| ≤ B) :
    (∑ a ∈ U, ∫ σ, P.logMark β Λ (ω a) σ ∂ν.toMeasure) -
        2 * B * (∑ a ∈ U, nonisolatedMark D ω a) ≤
      ∫ σ, (∑ a ∈ U, P.mark (ω a) (σ a)) - P.isolatedTilt β Λ I ω σ
        ∂ν.toMeasure.tilted (P.isolatedTilt β Λ I ω) := by
  let ρ := ν.toMeasure.tilted (P.isolatedTilt β Λ I ω)
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_tilted
    ((P.continuous_isolatedTilt β Λ I ω).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  let R (a : Site) (σ : SpinConfiguration N) :=
    if Isolated D ω a then P.logMark β Λ (ω a) (shift a σ) else P.mark (ω a) (σ a)
  have hr (a : Site) : Continuous (R a) := by
    by_cases ha : Isolated D ω a
    · simpa only [R, ite_eq_left ha, Function.comp_def] using
        (P.continuous_logMark β Λ (ω a)).comp (continuous_shift a)
    · simpa only [R, ite_eq_right ha, Function.comp_def] using
        (P.continuous_mark (ω a)).comp (continuous_apply a)
  have he (σ : SpinConfiguration N) :
      (∑ a ∈ U, P.mark (ω a) (σ a)) - P.isolatedTilt β Λ I ω σ = ∑ a ∈ U, R a σ := by
    rw [isolatedTilt, hIeq, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : Isolated D ω a <;> simp [R, ha]
  simp_rw [he]
  rw [integral_finsetSum U (f := R) (μ := ρ) (fun a _ =>
    (hr a).integrable_of_hasCompactSupport (.of_compactSpace _)),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  by_cases hi : Isolated D ω a
  · have haI : a ∈ I := hIeq.symm ▸ Finset.mem_filter.mpr ⟨ha, hi⟩
    simp only [R, nonisolatedMark, ite_eq_left hi, mul_zero, sub_zero]
    exact (P.integral_logMark_isolatedTilt hν hg hΛ hI ω haI).symm.le
  simp only [R, nonisolatedMark, ite_eq_right hi]
  by_cases hz : ω a = none
  · simp [hz, P.logMark_none, P.mark_none, nonemptyMark]
  rw [nonemptyMark, ite_eq_right hz, mul_one]
  have hbound {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
      {F : SpinConfiguration N → ℝ} (hf : ∀ σ, |F σ| ≤ B) : |∫ σ, F σ ∂μ| ≤ B := by
    have hn : ∀ᵐ σ ∂μ, ‖F σ‖ ≤ B :=
      ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hf σ
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hn
  have hu := (abs_le.mp (hbound (μ := ν.toMeasure) (P.abs_logMark_le β Λ hB (ω a)))).2
  have hl := (abs_le.mp (hbound (μ := ρ) (F := fun σ => P.mark (ω a) (σ a))
    (fun σ => hB (ω a) (σ a)))).1
  linarith only [hu, hl]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
end
