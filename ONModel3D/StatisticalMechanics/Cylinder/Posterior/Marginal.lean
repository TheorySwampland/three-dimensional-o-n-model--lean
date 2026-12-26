module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Redraw

/-! A uniform comparison with the product sphere law for every marginal of a periodic field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {I T : Type} [Fintype I] [AddCommGroup T] [Fintype T]
  {β h : ℝ} {p : Site →+ T}

variable {j : I ↪ T} {K : ℝ} {F : (I → Spin N) → ℝ}

omit [Fintype I] [Fintype T] [AddCommGroup T] in
theorem continuous_sample (N : ℕ+) (j : I ↪ T) :
    Continuous fun σ : T → Spin N => σ ∘ j :=
  continuous_pi fun _ => continuous_apply _

theorem pattern_le (β h : ℝ) (p : Site →+ T) (j : I ↪ T)
    (hF : Measurable F) (hp : ∀ η, 0 ≤ F η) (hb : ∀ η, ‖F η‖ ≤ K) :
    (∫ σ, F (σ ∘ j) ∂Ghost.law N β p h) ≤
      expense β h ^ Fintype.card I * ∫ η, F η ∂spinProduct N I := by
  let c := expense β h ^ Fintype.card I * ∫ η, F η ∂spinProduct N I
  have hm : Measurable fun σ : T → Spin N => F (σ ∘ j) :=
    hF.comp (continuous_sample N j).measurable
  have hi : Integrable (fun σ => F (σ ∘ j)) (Ghost.law N β p h) :=
    Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ fun _ => hb _)
  have hu : 0 ≤ ∫ σ, c - F (σ ∘ j) ∂Ghost.law N β p h := by
    rw [integral_field]
    apply div_nonneg _ (mul_pos (torusPartition_pos ..) (Activation.fieldFactor_pos ..)).le
    have hd := (continuous_density (N := N) β h p).integrable_of_hasCompactSupport
      (μ := spinProduct N T) (.of_compactSpace _)
    apply integral_nonneg_of_overwrite j
    · simp only [sub_mul]
      exact (hd.const_mul c).sub (hd.bdd_mul hm.aestronglyMeasurable
        (ae_of_all _ fun σ => hb (σ ∘ j)))
    intro σ
    have he (η : I → Spin N) : overwrite j σ η ∘ j = η := funext (overwrite_at _ _ _)
    have hd' := ((continuous_density β h p).comp (continuous_fill (j := j) σ)
      ).integrable_of_hasCompactSupport (μ := spinProduct N I) (.of_compactSpace _)
    simp only [Function.comp_def] at hd'
    simp only [he, sub_mul]
    rw [integral_sub (hd'.const_mul c) (hd'.bdd_mul hF.aestronglyMeasurable (ae_of_all _ hb)),
      integral_const_mul, sub_nonneg]
    exact redraw β h p j σ hF hp hb
  rw [integral_sub (integrable_const c) hi, integral_const, probReal_univ, one_smul,
    sub_nonneg] at hu
  exact hu

theorem marginal_le (N : ℕ+) (β h : ℝ) (p : Site →+ T) (j : I ↪ T) :
    (Ghost.law N β p h).map (fun σ => σ ∘ j) ≤
      ENNReal.ofReal (expense β h ^ Fintype.card I) • spinProduct N I := by
  apply Measure.le_iff.mpr
  intro S hS
  let F := S.indicator (fun _ => (1:ℝ))
  have hp : ∀ η, 0 ≤ F η := fun η => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hb : ∀ η, ‖F η‖ ≤ 1 := by
    intro η
    by_cases hx : η ∈ S <;> simp [F,hx]
  have hle := pattern_le β h p j (measurable_const.indicator hS) hp hb
  have hm := (continuous_sample N j).measurable
  rw [← integral_map hm.aemeasurable (measurable_const.indicator hS).aestronglyMeasurable,
    integral_indicator hS, integral_indicator hS, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hle
  rw [smul_apply, smul_eq_mul]
  simpa only [ENNReal.ofReal_mul (pow_nonneg (expense_pos β h).le _),
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hle

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
