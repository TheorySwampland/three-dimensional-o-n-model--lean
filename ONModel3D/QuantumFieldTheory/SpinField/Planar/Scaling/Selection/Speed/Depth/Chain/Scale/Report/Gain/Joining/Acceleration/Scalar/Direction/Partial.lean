module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Joint

/-! Variations of the external curve do not alter the derivative in the activity coordinate at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction

open Filter Metric
open scoped Classical Topology NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V I : Type} {C b D γ L s r K : ℝ} {M : ℕ}

set_option maxHeartbeats 900000

open ContinuousLinearMap (inr)

theorem same_partial {f g : ℝ → E → F}
    (hf : AnalyticAt ℝ (Function.uncurry f) 0)
    (hg : AnalyticAt ℝ (Function.uncurry g) 0)
    (he : ∀ x, f 0 x = g 0 x) (x : E) :
    fderiv ℝ (Function.uncurry f) 0 (0,x) = fderiv ℝ (Function.uncurry g) 0 (0,x) := by
  let A := inr ℝ ℝ E
  have h₁ := hf.differentiableAt.hasFDerivAt.comp_continuousLinearMap_of_eq A (map_zero A)
  have h₂ := hg.differentiableAt.hasFDerivAt.comp_continuousLinearMap_of_eq A (map_zero A)
  have h' : Function.uncurry f ∘ A = Function.uncurry g ∘ A := funext he
  rw [h'] at h₁
  exact DFunLike.congr_fun (h₁.unique h₂) x

theorem reindex {f : I → ℝ → E → F} (p : Cover f) (i : V → I) :
    Nonempty (Cover (fun v => f (i v))) :=
  ⟨⟨fun v => p.terms (i v),p.scale,p.cost,p.positive,p.bound,fun v => p.norm (i v),
    p.sum.mono fun _ h v => h (i v)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
