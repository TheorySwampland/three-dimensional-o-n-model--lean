module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.GibbsTilt

/-! Erasure of the linear potential inside marked windows in
continuity/quenched.md, lines 29–33. Only sites in the translated
windows can change their mean, by at most twice the uniform bound. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory

variable {N : ℕ+} (P : Perturbation N) {β B : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {Λ I : Finset Site} {G : Spin N → ℝ}

theorem linear_erasure_le (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hI : ∀ a ∈ I, ∀ c ∈ I, a ≠ c → ∀ x ∈ neighborhood Λ, ∀ y ∈ neighborhood Λ,
      a + x ≠ c + y)
    (ω : Site → Option (Fin 3)) (U : Finset Site) (hG : Continuous G) (hb : ∀ v, |G v| ≤ B) :
    (U.card : ℝ) * (∫ σ, G (σ 0) ∂ν.toMeasure) - 2 * B * (I.card : ℝ) * (Λ.card : ℝ) ≤
      ∫ σ, (∑ x ∈ U, G (σ x)) ∂ν.toMeasure.tilted (P.isolatedTilt β Λ I ω) := by
  let ρ := ν.toMeasure.tilted (P.isolatedTilt β Λ I ω)
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_tilted
    ((P.continuous_isolatedTilt β Λ I ω).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  let S := I.biUnion fun a => Λ.image (fun x => a + x)
  have hc : ((U.filter (· ∈ S)).card : ℝ) ≤ (I.card : ℝ) * (Λ.card : ℝ) := by
    have hs : S.card ≤ I.card * Λ.card :=
      Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_image_le
    exact_mod_cast (Finset.card_le_card
      (show U.filter (· ∈ S) ⊆ S from fun _ h => (Finset.mem_filter.mp h).2)).trans hs
  have hbound (μ : Measure (SpinConfiguration N)) [IsProbabilityMeasure μ] (x : Site) :
      |∫ σ, G (σ x) ∂μ| ≤ B := by
    have hn : ∀ᵐ σ ∂μ, ‖G (σ x)‖ ≤ B :=
      ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hb _
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hn
  let m := ∫ σ, G (σ 0) ∂ν.toMeasure
  have hm : |m| ≤ B := hbound _ _
  have hp (x : Site) : m - (∫ σ, G (σ x) ∂ρ) ≤ if x ∈ S then 2 * B else 0 := by
    split
    · linarith only [(abs_le.mp hm).2, (abs_le.mp (hbound ρ x)).1]
    · rename_i hx
      have hd (a : Site) (ha : a ∈ I) :
          DependsOn (fun σ : SpinConfiguration N => G (σ x)) ((fun y => a + y) '' (Λ : Set Site))ᶜ := by
        intro σ τ he
        apply congrArg G
        apply he x
        rintro ⟨y, hy, rfl⟩
        exact hx (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ hy⟩)
      have he := P.integral_isolatedTilt hν hg hI ω (F := fun σ => G (σ x))
        (hG.comp (continuous_apply x)) hd
      have ht := integral_translate x ν (F := fun σ => G (σ 0)) (hG.comp (continuous_apply 0))
      rw [(translationInvariant_iff ν).mp hν x] at ht
      simp only [shift, add_zero] at ht
      exact sub_nonpos.mpr (ht.trans he.symm).le
  have hl := Finset.sum_le_sum (s := U) fun x _ => hp x
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul] at hl
  rw [integral_finsetSum U (μ := ρ) (f := fun x (σ : SpinConfiguration N) => G (σ x)) (fun x _ =>
    (hG.comp (continuous_apply x)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply sub_le_comm.mp
  refine hl.trans ?_
  rw [mul_comm, mul_assoc (2 * B)]
  exact mul_le_mul_of_nonneg_left hc (mul_nonneg zero_le_two ((abs_nonneg _).trans hm))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
end
