module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Mean
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Expand the source and the tilt in the number of legs of each kind. On a finite graph the series is dominated by an exponential of the total window masses, so the spin mean may be read term by term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed Prediction Projection
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (partition partition_pos prior)
open scoped ENNReal ComplexConjugate
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {g : Graph I E}
  {a ψ b : I → ℝ}

/-- The numbers of positive single, negative single and double legs. -/
abbrev Count := ℕ × ℕ × ℕ

/-- The coefficient of a source with amplitudes h and p. -/
def coef (h p : ℝ) (t : Count) : ℂ :=
  (-Complex.I*h)^t.1/t.1.factorial * ((-Complex.I*p)^t.2.1/t.2.1.factorial * (1/t.2.2.factorial))

/-- A geometric bound with one ratio for each kind of leg. -/
def rate (A B D : ℝ) (t : Count) : ℝ := A^t.1 * (B^t.2.1 * D^t.2.2)

theorem coef_norm (h p : ℝ) (t : Count) :
    ‖coef h p t‖ = |h|^t.1/t.1.factorial * (|p|^t.2.1/t.2.1.factorial * (1/t.2.2.factorial)) := by
  simp [coef,norm_pow]

theorem coef_summable (h p : ℝ) {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    Summable fun t : Count => ‖coef h p t‖ * rate A B D t := by
  have h₁ := Real.summable_pow_div_factorial (|h| * A)
  have h₂ := Real.summable_pow_div_factorial (|p| * B)
  have h₃ := Real.summable_pow_div_factorial D
  have hh := h₁.mul_of_nonneg (h₂.mul_of_nonneg h₃ (fun _ => by positivity) fun _ => by positivity)
    (fun _ => by positivity) fun _ => by positivity
  refine hh.congr fun t => ?_
  simp only [coef_norm,rate,mul_pow]
  ring

/-- The product of the three exponential series. -/
theorem coef_hasSum (h p : ℝ) (u v w : ℂ) :
    HasSum (fun t : Count => coef h p t * (u^t.1 * (w^t.2.2 * v^t.2.1)))
      (Complex.exp (-Complex.I*(h*u+p*v)) * Complex.exp w) := by
  have h₁ := NormedSpace.expSeries_div_hasSum_exp (-Complex.I*h*u)
  have h₂ := NormedSpace.expSeries_div_hasSum_exp (-Complex.I*p*v)
  have h₃ := NormedSpace.expSeries_div_hasSum_exp w
  have hs (z : ℂ) : Summable fun n : ℕ => ‖z^n/n.factorial‖ := by
    simpa only [norm_div,norm_pow,Complex.norm_natCast] using Real.summable_pow_div_factorial ‖z‖
  have hh := h₁.mul (h₂.mul h₃ (summable_mul_of_summable_norm (hs _) (hs _)))
    (summable_mul_of_summable_norm (hs _) ((hs _).mul_norm (hs _)))
  rw [← Complex.exp_eq_exp_ℂ,← mul_assoc,← Complex.exp_add] at hh
  rw [show -Complex.I*(h*u+p*v) = -Complex.I*h*u+(-Complex.I*p*v) by ring]
  have ht (t : Count) : coef h p t * (u^t.1 * (w^t.2.2 * v^t.2.1)) =
      (-Complex.I*h*u)^t.1/t.1.factorial *
        ((-Complex.I*p*v)^t.2.1/t.2.1.factorial * (w^t.2.2/t.2.2.factorial)) := by
    rw [coef,mul_pow (-Complex.I*(h:ℂ)) u,mul_pow (-Complex.I*(p:ℂ)) v]
    ring
  simpa only [ht] using hh

omit [DecidableEq I] in
/-- Exchange a dominated sum with the spin mean. -/
theorem mean_hasSum {J : Type} [Countable J] {H : (I → Spin 2) → ℝ} (hH : Continuous H)
    {f : J → (I → Spin 2) → ℝ} {F : (I → Spin 2) → ℝ} {M : J → ℝ} (hf : ∀ t, Continuous (f t))
    (hM : ∀ t σ, |f t σ| ≤ M t) (hs : Summable M) (hF : ∀ σ, HasSum (fun t => f t σ) (F σ)) :
    HasSum (fun t => StatisticalMechanics.LeeYang.mean H (f t))
      (StatisticalMechanics.LeeYang.mean H F) := by
  have he : Continuous fun σ => Real.exp (H σ) := Real.continuous_exp.comp hH
  have hi := hasSum_integral_of_dominated_convergence (μ := prior I 2)
    (F := fun t σ => f t σ * Real.exp (H σ)) (fun t σ => M t * Real.exp (H σ))
    (fun t => ((hf t).mul he).aestronglyMeasurable)
    (fun t => .of_forall fun σ => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hM t σ) (Real.exp_pos _).le)
    (.of_forall fun σ => hs.mul_right _)
    (by
      simp only [tsum_mul_right]
      exact (he.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    (.of_forall fun σ => (hF σ).mul_right _)
  exact hi.div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
