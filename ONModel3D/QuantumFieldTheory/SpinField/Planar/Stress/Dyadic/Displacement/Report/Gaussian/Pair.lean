module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Numerator

/-!
# The replica identity for bounded sources on finite Gaussian reports
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open Matrix

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S U : Ω → Table I} {F G : Ω → ℝ} {M B : ℝ}

def cross (S U : Ω → Table I) (p : Ω × Ω) : ℝ :=
  Real.exp (S p.1 ⬝ᵥ U p.2)

def source (F G : Ω → ℝ) (p : Ω × Ω) : ℝ := F p.1 * G p.2

theorem source_test (hF : Test F M) (hG : Test G B) : Test (source F G) (M*B) :=
  (hF.comp measurable_fst).mul (hG.comp measurable_snd)

omit [IsProbabilityMeasure μ] in
theorem integral_cross (hc : Integrable (cross S U) (μ.prod μ))
    (hF : Test F M) (hG : Test G B) :
    Integrable (fun p => source F G p * cross S U p) (μ.prod μ) :=
  hc.bdd_mul (source_test hF hG).1.aestronglyMeasurable (c := M*B)
    (.of_forall fun p => (Real.norm_eq_abs _).le.trans ((source_test hF hG).2 p))

omit [IsProbabilityMeasure μ] in
theorem integral_two (hS : Measurable S) (hU : Measurable U)
    (hc : Integrable (cross S U) (μ.prod μ)) :
    Integrable (fun p : (Ω × Ω) × Table I =>
      likelihood (S p.1.1) p.2 * likelihood (U p.1.2) p.2) ((μ.prod μ).prod (law I)) := by
  have hm : Measurable (fun p : (Ω × Ω) × Table I =>
      likelihood (S p.1.1) p.2 * likelihood (U p.1.2) p.2) :=
    (measurable_observation (hS.comp measurable_fst)).mul
      (measurable_observation (hU.comp measurable_snd))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall (fun p => integrable_pair (S p.1) (U p.2)), ?_⟩
  simp only [Real.norm_eq_abs, abs_of_pos
    (mul_pos (likelihood_pos _ _) (likelihood_pos _ _)), likelihood_overlap]
  exact hc

theorem pair_identity (hS : Measurable S) (hU : Measurable U)
    (hc : Integrable (cross S U) (μ.prod μ)) (hF : Test F M) (hG : Test G B) :
    Integrable (fun z => numerator μ S F z * numerator μ U G z) (law I) ∧
      (∫ z, numerator μ S F z * numerator μ U G z ∂law I) =
      ∫ p, source F G p * cross S U p ∂μ.prod μ := by
  let k (p : Ω × Ω) (z : Table I) :=
    source F G p * (likelihood (S p.1) z * likelihood (U p.2) z)
  have hs := source_test hF hG
  have hi : Integrable (Function.uncurry k) ((μ.prod μ).prod (law I)) :=
    (integral_two hS hU hc).bdd_mul (hs.1.comp measurable_fst).aestronglyMeasurable
      (c := M*B) (.of_forall fun p => (Real.norm_eq_abs _).le.trans (hs.2 p.1))
  have he (z : Table I) :
      (∫ p, k p z ∂μ.prod μ) = numerator μ S F z * numerator μ U G z := by
    have hh (p : Ω × Ω) : k p z =
        (F p.1 * likelihood (S p.1) z) * (G p.2 * likelihood (U p.2) z) := by
      unfold k source
      ring
    simp_rw [hh]
    exact integral_prod_mul (fun σ => F σ * likelihood (S σ) z)
      (fun τ => G τ * likelihood (U τ) z)
  have hp (p : Ω × Ω) :
      (∫ z, k p z ∂law I) = source F G p * cross S U p := by
    unfold k cross
    rw [integral_const_mul, likelihood_overlap]
  constructor
  · have hi' := hi.integral_prod_right
    change Integrable (fun z => ∫ p, k p z ∂μ.prod μ) (law I) at hi'
    simp_rw [he] at hi'
    exact hi'
  · have hswap := integral_integral_swap hi
    simp_rw [he,hp] at hswap
    exact hswap.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
