module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Basic
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle
import Mathlib.Tactic

/-! A test of the past factors from any integrable function of the next
increment. Replacing that increment by a fresh copy avoids choosing versions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}
variable [Fintype ι]

theorem update_preserving (Δ : ℝ) (j : Fin m) :
    MeasurePreserving (fun z : Sample m ι × State ι => Function.update z.1 j z.2)
      ((law m ι Δ).prod (step ι Δ)) (law m ι Δ) :=
  Stiffness.Mark.measurePreserving_update (step ι Δ) j

theorem integrable_increment (Δ : ℝ) (j : Fin m) {f : Sample m ι → ℝ}
    (hf : Integrable f (law m ι Δ))
    (hpast : ∀ W W', (∀ l < j, W l = W' l) → f W' = f W)
    {g : State ι → ℝ} (hg : Integrable g (step ι Δ)) :
    Integrable (fun W => f W * g (W j)) (law m ι Δ) := by
  have hm := update_preserving (ι := ι) Δ j
  have hi := (increment_preserving Δ j).integrable_comp_of_integrable hg
  refine (hm.integrable_comp (hf.aestronglyMeasurable.mul hi.aestronglyMeasurable)).mp ?_
  refine (hf.mul_prod hg).congr (ae_of_all _ fun z => ?_)
  have he : f (Function.update z.1 j z.2) = f z.1 :=
    hpast _ _ fun l hl => (Function.update_of_ne hl.ne _ _).symm
  simp only [Function.comp_apply,Pi.mul_apply,he,Function.update_self]

theorem integral_increment (Δ : ℝ) (j : Fin m) {f : Sample m ι → ℝ}
    (hf : Integrable f (law m ι Δ))
    (hpast : ∀ W W', (∀ l < j, W l = W' l) → f W' = f W)
    {g : State ι → ℝ} (hg : Integrable g (step ι Δ)) :
    (∫ W, f W * g (W j) ∂law m ι Δ) = (∫ W, f W ∂law m ι Δ) * ∫ y, g y ∂step ι Δ := by
  have hi := integrable_increment Δ j hf hpast hg
  erw [Stiffness.Mark.integral_resample (step ι Δ) j hi]
  have he (W : Sample m ι) (y) : f (Function.update W j y) = f W :=
    hpast _ _ fun l hl => (Function.update_of_ne hl.ne _ _).symm
  simp only [he,Function.update_self,integral_const_mul,integral_mul_const]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
