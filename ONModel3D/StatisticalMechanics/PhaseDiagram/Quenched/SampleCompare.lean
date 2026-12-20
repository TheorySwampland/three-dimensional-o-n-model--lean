module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BoxSampling
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Cost

/-! Comparison at a marked site, continuity/quenched.md, lines 51–55 and 82.
The factor from the probability of a mark cancels the sampling denominator,
so the error is controlled by the unconditioned spin marginal. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] (P : Perturbation N)
  {s b B : ℝ} {F G : SpinConfiguration N → ℝ}

theorem abs_sample_sub_le (β : ℝ) (π : Site →+ T) (x : ℝ) (hs : Valid s P.c) (hs' : 0 < s)
    (hmark : ∀ j v, |P.mark j v| ≤ B) (j : Fin 3) (hF : Continuous F) (hG : Continuous G) :
    |P.sample β π s x j F - P.sample β π s x j G| ≤
      Real.exp (4 * B) * P.c j * ∫ σ, |F σ - G σ| ∂(P.state β π hs x).toMeasure := by
  have hc : Continuous (fun σ => |F σ - G σ|) := (hF.sub hG).abs
  have h := P.sum_mass_mark_law_le β π x hs.nonneg hs.total hmark 0 j
    (F := fun η => |F (extendPeriod π η) - G (extendPeriod π η)|)
    (hc.comp (continuous_extendPeriod N π)) (fun _ => abs_nonneg _)
  rw [sample, sample, ← sub_div, abs_div, abs_of_pos hs', div_le_iff₀ hs',
    P.integral_state β π hs x hc]
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (mass_nonneg hs.nonneg hs.coeff hs.total ω)]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg hs.nonneg hs.coeff hs.total ω)
  by_cases hω : ω 0 = some j
  · simp only [ite_eq_left hω]
    have hi {K : SpinConfiguration N → ℝ} (hk : Continuous K) :
        Integrable (fun η => K (extendPeriod π η)) (P.law β π s x ω).toMeasure :=
      (hk.comp (continuous_extendPeriod N π)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_sub (hi hF) (hi hG)]
    exact abs_integral_le_integral_abs
  · simp [hω]

theorem abs_sample_log_sub_le (β : ℝ) (π : Site →+ T) (x : ℝ) (hs : Valid s P.c) (hs' : 0 < s)
    (hmark : ∀ j v, |P.mark j v| ≤ B) (j : Fin 3) (hF : Continuous F) (hG : Continuous G)
    (hb : 0 < b) (hFb : ∀ σ, b ≤ F σ) (hGb : ∀ σ, b ≤ G σ) :
    |P.sample β π s x j (fun σ => Real.log (F σ)) -
      P.sample β π s x j (fun σ => Real.log (G σ))| ≤
      Real.exp (4 * B) * P.c j / b * ∫ σ, |F σ - G σ| ∂(P.state β π hs x).toMeasure := by
  have hf := hF.log (fun σ => (hb.trans_le (hFb σ)).ne')
  have hg := hG.log (fun σ => (hb.trans_le (hGb σ)).ne')
  refine (P.abs_sample_sub_le β π x hs hs' hmark j hf hg).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, ← integral_div]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (P.coeff j))
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (((hF.sub hG).abs.div_const b).integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun σ => abs_log_sub_log_le hb (hFb σ) (hGb σ))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
