module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Substitute

/-! Separate the derivative with respect to a single
activity from the derivative of the moving lift. -/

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

variable [CompleteSpace E] [CompleteSpace V]
    {J : U →L[ℝ] E} {S : E →L[ℝ] E} {R : V →L[ℝ] E × V}
    (seed : Series U (E × V)) (g : Series G (E × V)) (f : ℝ → E × V →L[ℝ] G)

theorem moving (hi : ∀ x, seed.terms 1 (fun _ => (0,x)) = (J x,0))
    (hf : AnalyticAt ℝ f 0)
    (hr : ‖R‖ ≤ b^(3-γ))
    (ht : ∀ x, g.terms 1 (fun _ => (0,f 0 x)) = linear S R x) :
    Law J S b γ seed.run (substitute g f) :=
  ⟨seed.expansion.analyticAt.hasStrictFDerivAt,(substitute_analytic g f hf).hasStrictFDerivAt,
    seed.base,.of_forall (substitute_zero g f),seed.error hi,R,hr,substitute_error g f ht⟩

end Multi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
