module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Activity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate any scalar observation of any level by its finite
iteration, retaining the geometric decay of that level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n k j : ℕ} {P : ℕ → Set E} {Q : ℕ → Set F} {f g : ℝ → E}
open Acceleration.Bundle (Sheet get repeatAlong)
open Acceleration.Scalar (Hull embed extend)
variable {ι : Type} {a b : ι} {U : AddSubgroup (E × E)} {V : AddSubgroup (F × F)}
    {x y : ℂ → Hull (Sheet ι E)}


variable {M H J : ℕ} {C B D γ L s r : ℝ} {d : Data E F}
    {seed : ι → ℝ → F → E} {step : ℝ → E → E}
    {m m' : ℕ → Bool}

open Metric Translation
variable (p : Scalar.Common M C B D γ L s r d seed step)

variable [CompleteSpace E] {R : Range E F} (ℓ : E →L[ℝ] ℝ)


def estimate (a : ι) (m : ℕ → Bool) (j n : ℕ) :=
  let X := p.curve.path.process m
  read a ℓ ∘ X.activity (X.stage n) j

omit [CompleteSpace E] in
theorem estimate_smooth :
    DifferentiableOn ℂ (estimate p ℓ a m j n) (Metric.ball 0 s) :=
  (read a ℓ).differentiable.comp_differentiableOn
    (p.curve.path.patch.regular.field (p.curve.path.patch.smooth m n) j)

omit [CompleteSpace E] in
theorem value_error (a : ι) (m : ℕ → Bool) (j n : ℕ) {t : ℂ} (ht : t ∈ Metric.ball 0 s) :
    ‖value p ℓ a m j t - estimate p ℓ a m j n t‖ ≤
      2*‖ℓ‖*price C L*rate B D γ^j / 2^n := by
  have hu := p.curve.path.patch.trial t ht
  have hd := ((p.curve.path.solves m t ht).error n).symm.mono hu.scale.slack_pos.le
    hu.scale.rate_pos.le (div_le_div_of_nonneg_right (p.curve.path.patch.cost_le ht)
      (by positivity))
  have he := field_close hu.scale hu.bounds hd j
  rw [value,estimate,Function.comp_apply,← map_sub]
  refine ((read a ℓ).le_of_opNorm_le (read_bound _ _) _).trans
    ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq ?_)
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
