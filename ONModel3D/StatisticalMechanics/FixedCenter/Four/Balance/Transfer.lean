module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Square
import Mathlib.Tactic

/-! The square comparison furnished by reloading passes to any rotation
preserving the Gaussian reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph N V E} {b D C R B : ℝ} {n : ℕ} {ν : Measure (World N V E (2*n))}

omit [DecidableEq V] [DecidableEq E] in
theorem Square.map (h : Square G b D ν) {f : World N V E (2*n) → World N V E (2*n)}
    (hf : MeasurePreserving f (G.law (2*n) (Ito.size b n)) (G.law (2*n) (Ito.size b n))) :
    Square G b D (ν.map f) := by
  intro F hm hi
  have he := hf.hasLaw.integral_comp hi.aestronglyMeasurable
  have hp := hf.measurable.aemeasurable (μ := ν)
  rw [integrable_map_measure hm.aestronglyMeasurable hp,
    integral_map hp hm.abs.aestronglyMeasurable,← he]
  exact h (hm.comp hf.measurable) (hf.integrable_comp_of_integrable hi)

theorem Square.reload {π : World N V E (2*n) → Finset E → ℝ}
    {ρ : World N V E (2*n) → ℝ} (hd : Fill.Degree G) (hC : 1 ≤ C)
    (hκ : 1/2 ≤ Clip.κ (2*n) (Ito.size b n) R) (hp : Reload.Plan C π)
    (ht : Reload.Tilt (G.law (2*n) (Ito.size b n)) ρ B) :
    Square G b (Reload.factor G C B) (Reload.law G (2*n) (Ito.size b n) C R π ρ) :=
  fun {_} hm hi => Reload.square hd hC hκ hp ht hm hi

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
