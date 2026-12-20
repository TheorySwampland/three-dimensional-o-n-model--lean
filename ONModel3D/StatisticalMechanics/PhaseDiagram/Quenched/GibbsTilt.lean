module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.GibbsRatio
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MarkKernel

/-! The isolated-mark change of measure in continuity/quenched.md, lines 29–33.
Its exponential has mass one. The exterior law is unchanged, including
the conditional log weights on the boundary layers of all marked windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory

variable {N : ℕ+} (P : Perturbation N) {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {Λ I : Finset Site} {F : SpinConfiguration N → ℝ}

def isolatedTilt (β : ℝ) (Λ I : Finset Site) (ω : Site → Option (Fin 3))
    (σ : SpinConfiguration N) : ℝ :=
  ∑ a ∈ I, (P.mark (ω a) (σ a) - P.logMark β Λ (ω a) (shift a σ))

theorem continuous_isolatedTilt (β : ℝ) (Λ I : Finset Site) (ω : Site → Option (Fin 3)) :
    Continuous (P.isolatedTilt β Λ I ω) :=
  continuous_finsetSum I fun a _ => ((P.continuous_mark (ω a)).comp (continuous_apply a)).sub
    ((P.continuous_logMark β Λ (ω a)).comp (continuous_shift a))

section

variable (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hI : ∀ a ∈ I, ∀ c ∈ I, a ≠ c → ∀ x ∈ neighborhood Λ, ∀ y ∈ neighborhood Λ,
      a + x ≠ c + y)

include hν hg hI

theorem integral_exp_isolatedTilt_mul (ω : Site → Option (Fin 3))
    (hF : Continuous F) (hd : ∀ a ∈ I, DependsOn F ((fun x => a + x) '' (Λ : Set Site))ᶜ) :
    (∫ σ, Real.exp (P.isolatedTilt β Λ I ω σ) * F σ ∂ν.toMeasure) =
      ∫ σ, F σ ∂ν.toMeasure := by
  obtain ⟨B, _, _, hB⟩ := P.exists_bounds 0
  refine Eq.trans ?_ (integral_gibbs_ratio_product hν hg (W := fun a => P.factor (ω a))
    (fun a => P.continuous_factor (ω a)) (fun a => P.factor_mem hB (ω a))
    (Real.exp_pos (-B)) hI hF hd)
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [isolatedTilt, Real.exp_sum]
  refine congrArg (· * F σ) (Finset.prod_congr rfl fun a _ => ?_)
  simpa only [shift, add_zero] using P.exp_sub_logMark β Λ hB (ω a) (shift a σ)

theorem integral_exp_isolatedTilt (ω : Site → Option (Fin 3)) :
    (∫ σ, Real.exp (P.isolatedTilt β Λ I ω σ) ∂ν.toMeasure) = 1 := by
  simpa only [mul_one, integral_const, probReal_univ, one_smul] using
    P.integral_exp_isolatedTilt_mul hν hg hI ω (F := fun _ => 1)
      continuous_const (fun _ _ _ _ _ => rfl)

theorem logTilt_isolatedTilt (ω : Site → Option (Fin 3)) :
    Length.logTilt ν.toMeasure (P.isolatedTilt β Λ I ω) = 0 := by
  rw [Length.logTilt, P.integral_exp_isolatedTilt hν hg hI ω, Real.log_one]

theorem integral_isolatedTilt (ω : Site → Option (Fin 3))
    (hF : Continuous F) (hd : ∀ a ∈ I, DependsOn F ((fun x => a + x) '' (Λ : Set Site))ᶜ) :
    (∫ σ, F σ ∂ν.toMeasure.tilted (P.isolatedTilt β Λ I ω)) =
      ∫ σ, F σ ∂ν.toMeasure := by
  rw [integral_tilted, P.integral_exp_isolatedTilt hν hg hI ω]
  simp only [div_one, smul_eq_mul]
  exact P.integral_exp_isolatedTilt_mul hν hg hI ω hF hd

end

theorem integral_logMark_isolatedTilt (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hΛ : (0 : Site) ∈ Λ)
    (hI : ∀ a ∈ I, ∀ c ∈ I, a ≠ c → ∀ x ∈ neighborhood Λ, ∀ y ∈ neighborhood Λ,
      a + x ≠ c + y)
    (ω : Site → Option (Fin 3)) {a : Site} (ha : a ∈ I) :
    (∫ σ, P.logMark β Λ (ω a) (shift a σ) ∂ν.toMeasure.tilted (P.isolatedTilt β Λ I ω)) =
      ∫ σ, P.logMark β Λ (ω a) σ ∂ν.toMeasure := by
  have hc := P.continuous_logMark β Λ (ω a)
  have hd (c : Site) (hc : c ∈ I) :
      DependsOn (fun σ => P.logMark β Λ (ω a) (shift a σ))
        ((fun x => c + x) '' (Λ : Set Site))ᶜ := by
    intro σ τ he
    apply P.dependsOn_logMark β hΛ (ω a)
    intro y hy
    obtain ⟨hyn, hyl⟩ := Finset.mem_sdiff.mp hy
    apply he (a + y)
    rintro ⟨x, hx, hxy⟩
    by_cases hca : c = a
    · subst c
      exact hyl (add_left_cancel hxy ▸ hx)
    · exact hI c hc a ha hca x (subset_neighborhood Λ hx) y hyn hxy
  refine (P.integral_isolatedTilt hν hg hI ω (hc.comp (continuous_shift a)) hd).trans ?_
  simp only [Function.comp_apply]
  rw [← integral_translate a ν hc, (translationInvariant_iff ν).mp hν a]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
end
