module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Payment

/-! Conditional comparison of scalar exponential tests using only the reference angular integration formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram
open Five.Change (Moment)
open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  {μ ν : Measure Ω} {D B : ℝ} {R : Ω → S} {θ : Ω → V → Circle}
  {χ : E → XY.Charge V} {A : S → E → ℝ}

theorem Projects.compare (g : Projects μ R θ χ A)
    {F G : S → (V → Circle) → ℝ}
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (cf : ∀ r, Continuous (F r)) (cg : ∀ r, Continuous (G r))
    (h : ∀ ω, (∀ e, 0 ≤ A (R ω) e) →
      (∫ y, Real.exp (F (R ω) y) ∂law χ (A (R ω))) ≤
        ∫ y, Real.exp (G (R ω) y) ∂law χ (A (R ω)))
    (hm : Moment μ (fun ω => G (R ω) (θ ω)) B) :
    Moment μ (fun ω => F (R ω) (θ ω)) B := by
  refine g.transfer hf hg ?_ hm
  intro ω hA
  have hi {f : (V → Circle) → ℝ} (hc : Continuous f) :
      Integrable (fun y => Real.exp (f y)) (law χ (A (R ω))) :=
    hc.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi (cf _)) (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal (hi (cg _)) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (h ω hA)

omit [Fintype V] in
theorem continuous_complexScore (ξ : J → XY.Charge V) (w : J → ℂ) :
    Continuous (complexScore ξ w) :=
  continuous_finsetSum _ fun j _ => Complex.continuous_re.comp
    (continuous_const.mul (continuous_subtypeVal.comp (map_continuous (ξ j))))

theorem measurable_complexScore (ξ : J → XY.Charge V) {w : S → J → ℂ} (hw : Measurable w) :
    Measurable (Function.uncurry fun r => complexScore ξ (w r)) := by
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  exact Complex.continuous_re.measurable.comp
    ((((measurable_pi_apply j).comp hw).comp measurable_fst).mul
      ((continuous_subtypeVal.comp (map_continuous (ξ j))).measurable.comp measurable_snd))

theorem measurable_payment (χ : E → XY.Charge V) (ξ : J → XY.Charge V)
    (hA : Measurable A) {b : S → J → ℝ} (hb : Measurable b) :
    Measurable fun r => payment χ ξ (A r) (b r) :=
  Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).comp hb).mul
    (measurable_auxiliary χ ξ hA hb (ξ j))

omit [Fintype J] in
theorem measurable_modulus {w : S → J → ℂ} (hw : Measurable w) :
    Measurable fun r j => ‖w r j‖ :=
  Measurable.of_eval fun j => ((measurable_pi_apply j).comp hw).norm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
