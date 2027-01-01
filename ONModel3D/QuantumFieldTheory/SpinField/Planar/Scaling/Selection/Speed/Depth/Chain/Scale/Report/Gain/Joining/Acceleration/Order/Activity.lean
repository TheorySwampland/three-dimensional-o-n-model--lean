module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Homogeneous
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use a continuous scalar functional on one coordinate of
the calibrated field at an arbitrary level. -/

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

variable [CompleteSpace E]  (ℓ : E →L[ℝ] ℝ)


def value (a : ι) (m : ℕ → Bool) (j : ℕ) (t : ℂ) :=
  read a ℓ (p.curve.path.B m t j)

omit [CompleteSpace E] in
theorem value_real {t : ℝ} (ht : (t:ℂ) ∈ Metric.ball 0 s) :
    value p ℓ a m j t = (ℓ (p.activity m t a j):ℂ) := by
  rw [value,← (p.curve.recover ht m).2,read_real]
  rfl

theorem value_smooth :
    DifferentiableOn ℂ (value p ℓ a m j) (Metric.ball 0 s) :=
  (read a ℓ).differentiable.comp_differentiableOn (p.curve.path.B_smooth m j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
