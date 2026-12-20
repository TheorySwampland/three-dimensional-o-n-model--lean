module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MarkKernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SampleCompare

/-! The first and last replacements in continuity/quenched.md, line 82.
Both logarithms have arguments bounded below by the same single-site
weight bound. The change of sampling density enters only the marked term. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] (P : Perturbation N) {s B : ℝ}

theorem abs_mark_compare_le (β : ℝ) (π : Site →+ T) (x : ℝ) (hs : Valid s P.c) (hs' : 0 < s)
    (hmark : ∀ j v, |P.mark j v| ≤ B) (j : Fin 3) (Λ : Finset Site) (a : ℕ) :
    let F := P.logMark β Λ (some j)
    let G := fun σ => Real.log (boxMean a (P.factor (some j)) σ)
    let μ := P.state β π hs x
    |(P.sample β π s x j F - P.c j * ∫ σ, F σ ∂μ.toMeasure) -
      (P.sample β π s x j G - P.c j * ∫ σ, G σ ∂μ.toMeasure)| ≤
      (Real.exp (4 * B) * P.c j / Real.exp (-B) + P.c j / Real.exp (-B)) *
        ∫ σ, |conditional β Λ (P.factor (some j)) σ - boxMean a (P.factor (some j)) σ|
          ∂μ.toMeasure := by
  intro F G μ
  have hw := P.continuous_factor (some j)
  have hb := Real.exp_pos (-B)
  have hW := P.factor_mem hmark (some j)
  have h₁ (σ) := (conditional_mem β Λ hw hW σ).1
  have h₂ (σ) := (boxMean_mem_Icc a hW σ).1
  have hc := continuous_conditional β Λ hw
  have ha := continuous_boxMean a hw
  rw [sub_sub_sub_comm, add_mul]
  refine (abs_sub _ _).trans (add_le_add
    (P.abs_sample_log_sub_le β π x hs hs' hmark j hc ha hb h₁ h₂) ?_)
  have hF : Continuous F := P.continuous_logMark β Λ (some j)
  have hG : Continuous G := continuous_log_boxMean a hw hb hW
  rw [← mul_sub, abs_mul, abs_of_nonneg (P.coeff j), div_mul_eq_mul_div, mul_div_assoc,
    ← integral_div, ← integral_sub (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hG.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (P.coeff j)
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (((hc.sub ha).abs.div_const _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun σ => abs_log_sub_log_le hb (h₁ σ) (h₂ σ))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
