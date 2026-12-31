module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Series
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The moving isolated lift can be substituted after
summing the static support expansion. The parameter
derivative of the lift multiplies a vanishing input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology


open ContinuousLinearMap (fst snd inl)
variable {E U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C b D γ : ℝ} {M : ℕ}

namespace Multi

open scoped NNReal ENNReal
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable (g : Series G U) (f : ℝ → E →L[ℝ] G)

def substitute (t : ℝ) (x : E) := g.run 0 (f t x)

variable [CompleteSpace U]

theorem substitute_zero (t : ℝ) : substitute g f t 0 = 0 := by
  rw [substitute,map_zero,g.base]

theorem substitute_analytic (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (Function.uncurry (substitute g f)) 0 := by
  have hf₀ : AnalyticAt ℝ f ((fst ℝ ℝ E) 0) := hf
  have ha : AnalyticAt ℝ (fun y : ℝ × E => f y.1 y.2) 0 :=
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] G)).analyticAt_bilinear _).comp
      ((hf₀.comp ((fst ℝ ℝ E).analyticAt 0)).prod ((snd ℝ ℝ E).analyticAt 0))
  have hu : AnalyticAt ℝ (Function.uncurry g.run) ((0:ℝ),f 0 0) := by
    rw [map_zero]
    exact g.expansion.analyticAt
  let k := fun y : ℝ × E => ((0:ℝ),f y.1 y.2)
  have ht : AnalyticAt ℝ (Function.uncurry g.run) (k 0) := hu
  exact ht.comp (show AnalyticAt ℝ k 0 from ((analyticAt_const (v := (0:ℝ))).prod ha))

theorem substitute_error {J : E → U}
    (hj : ∀ x, g.terms 1 (fun _ => (0,f 0 x)) = J x) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 (0:E), ‖substitute g f 0 x - J x‖ ≤ C*‖x‖*‖x‖ := by
  let L : G → U := fun y => g.terms 1 (fun _ => (0,y))
  obtain ⟨C,h⟩ := g.error (J := L) (fun _ => rfl)
  refine ⟨max C 0 * ‖f 0‖ * ‖f 0‖,?_⟩
  have ht : Tendsto (f 0) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (f 0).continuous.tendsto 0
  filter_upwards [ht.eventually h] with x hx
  rw [show L (f 0 x) = J x from hj x] at hx
  refine hx.trans ?_
  rw [mul_assoc C]
  refine (mul_le_mul (le_max_left C 0)
    (mul_le_mul ((f 0).le_opNorm x) ((f 0).le_opNorm x) (norm_nonneg _)
      (by positivity)) (by positivity) (le_max_right _ _)).trans_eq ?_
  ring

end Multi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
