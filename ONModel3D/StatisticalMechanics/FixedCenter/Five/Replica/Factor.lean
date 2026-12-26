module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Channel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! Positivity and measurability of the finite Gaussian likelihood factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

omit [Fintype κ] in
theorem factor_pos (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (A : Signal ι) (a : Option κ) (x : E) :
    0 < factor μ b σ A a x :=
  div_pos (pdf_pos (scale_pos b hσ a) _ _)
    (density_pos μ measurable_id (scale_pos b hσ a) _)

omit [Fintype κ] in
theorem continuous_factor (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (a : Option κ) :
    Continuous (fun u : E × Signal ι => factor μ b σ u.2 a u.1) := by
  have hr := (continuous_reading (ι := ι) b a).comp (continuous_snd (X := E))
  have hp := (continuous_pdf (ι := ι) (scale b σ a)).comp (continuous_fst.prodMk hr)
  have hd := (continuous_density μ measurable_id (scale b σ a)).comp hr
  exact hp.div hd fun u => (density_pos μ measurable_id (scale_pos b hσ a) _).ne'

theorem likelihood_pos (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (x : Stack κ ι) (A : Signal ι) :
    0 < likelihood μ b σ x A :=
  mul_pos (mul_pos (pdf_pos hσ _ _) (pdf_pos (by positivity) _ _))
    (Finset.prod_pos fun _ _ => factor_pos μ b hσ _ _ _)

theorem continuous_likelihood (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) :
    Continuous (fun u : Sample κ ι => likelihood μ b σ u.1 u.2) := by
  have hp := (continuous_pdf (ι := ι) σ).comp
    (((continuous_replica (ι := ι) (κ := κ) none).comp
      (continuous_fst (Y := Signal ι))).prodMk (continuous_fst.comp continuous_snd))
  have hq := (continuous_pdf (ι := ι) (Real.sqrt 3 * σ)).comp
    (continuous_snd (X := Stack κ ι))
  refine (hp.mul hq).mul (continuous_finsetProd _ fun j _ => ?_)
  have h := (continuous_factor μ b hσ (some j)).comp
    (((continuous_replica (some j)).comp continuous_fst).prodMk continuous_snd)
  exact h

theorem measurable_likelihood (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) :
    Measurable (fun u : Sample κ ι => likelihood μ b σ u.1 u.2) :=
  (continuous_likelihood μ b hσ).measurable

/-- Conditional density relative to the stack prior. -/
def stackFactor (μ : Measure E) (b : κ → Bool) (σ : ℝ) (A : Signal ι) (x : Stack κ ι) : ℝ :=
  ∏ a, factor μ b σ A a (Linear.replica x a)

theorem stackFactor_pos (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (A : Signal ι) (x : Stack κ ι) :
    0 < stackFactor μ b σ A x :=
  Finset.prod_pos fun _ _ => factor_pos μ b hσ _ _ _

theorem continuous_stackFactor (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) :
    Continuous (fun u : Sample κ ι => stackFactor μ b σ u.2 u.1) := by
  refine continuous_finsetProd _ fun a _ => ?_
  have h := (continuous_factor μ b hσ a).comp
    (((continuous_replica a).comp continuous_fst).prodMk continuous_snd)
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
