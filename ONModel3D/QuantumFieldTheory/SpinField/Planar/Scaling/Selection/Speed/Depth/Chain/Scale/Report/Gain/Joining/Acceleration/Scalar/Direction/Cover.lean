module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Reindex

/-! A bounded common expansion retains its full radius after evaluating one direction. The real neighborhood is independent of the selected direction. -/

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

variable {f : V × I → ℝ → E → F} (p : Cover f)

def slice (v : V) : Cover (fun i => f (v,i)) where
  terms i := p.terms (v,i)
  scale := p.scale
  cost := p.cost
  positive := p.positive
  bound := p.bound
  norm i := p.norm (v,i)
  sum := p.sum.mono fun _ hy i => hy (v,i)

variable [CompleteSpace F]
include p

theorem real_sheet :
    ∀ᶠ x : ℝ × Sheet I E in 𝓝 0, ∀ v : V, ∀ i,
      select F V I v (parallel f x.1 (duplicate E V I x.2)) i = f (v,i) x.1 (x.2 i) := by
  let A := (ContinuousLinearMap.id ℝ ℝ).prodMap (duplicate E V I)
  have ht := A.continuous.tendsto 0
  rw [map_zero] at ht
  filter_upwards [ht.eventually p.represents] with x hx v i
  exact hx.2 (v,i)

theorem real_near (K : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v : V, ∀ x : Sheet I E, ‖x‖ ≤ K*‖t‖ →
      ∀ i, parallel (fun j => f (v,j)) t x i = f (v,i) t (x i) := by
  filter_upwards [p.near K] with t ht v x hx i
  have he (j : I) :
      select F V I v (parallel f t (duplicate E V I x)) j = f (v,j) t (x j) :=
    ht _ (((duplicate E V I).le_of_opNorm_le (duplicate_norm E V I) x).trans
      ((one_mul _).le.trans hx)) (v,j)
  rw [parallel_eq _ he,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
