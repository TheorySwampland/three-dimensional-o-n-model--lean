module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Form

/-! Projection commutes with the linear term and decreases the norm of the nonlinear remainder by at least the same factor as the original estimate. -/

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

variable (v : V) (A : E →L[ℝ] F)
    {g : Hull (Sheet (V × I) E) → Hull (Sheet (V × I) F)}
    {f : Hull (Sheet I E) → Hull (Sheet I F)}

theorem project_error
    (hs : s ≤ r)
    (he : ∀ x, ‖x‖ ≤ s → f x = extend (select F V I v) (g (extend (duplicate E V I) x)))
    (hC : 0 ≤ C)
    (hl : ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
      ‖g x - extend (repeatAlong id A) x - (g y - extend (repeatAlong id A) y)‖ ≤ C*‖x-y‖)
    (x : Hull (Sheet I E)) (hx : ‖x‖ ≤ s) (y : Hull (Sheet I E)) (hy : ‖y‖ ≤ s) :
    ‖f x - extend (repeatAlong id A) x - (f y - extend (repeatAlong id A) y)‖ ≤ C*‖x-y‖ := by
  let L := extend (duplicate E V I)
  have h₁ : ‖L x‖ ≤ r := (lift_le x).trans (hx.trans hs)
  have h₂ : ‖L y‖ ≤ r := (lift_le y).trans (hy.trans hs)
  have h₃ : ‖L x-L y‖ ≤ ‖x-y‖ := by rw [← map_sub]; exact lift_le _
  have h := hl (L x) h₁ (L y) h₂
  rw [he _ hx,he _ hy,← project_linear v A x,← project_linear v A y,← map_sub,
    ← map_sub,← map_sub]
  exact (select_le v _).trans (h.trans (mul_le_mul_of_nonneg_left h₃ hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
