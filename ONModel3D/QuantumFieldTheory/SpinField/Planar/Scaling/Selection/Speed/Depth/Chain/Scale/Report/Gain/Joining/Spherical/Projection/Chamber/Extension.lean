module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Port

/-! Only the initial width needs the nonzero companion. At every
other width use the same signed chart with zero correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Atlas (Cell)
open Projection.Carrier (State)
open scoped Classical

variable {W G : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ε H k : ℝ} {n : ℕ}

local notation "C" => State W (sheet ε)

set_option maxHeartbeats 1000000

theorem expand (J : Cell n → W →L[ℝ] sheet ε) (hJ : ∀ i, ‖J i‖ ≤ H) (hH : 0 ≤ H) :
    ∃ A : ∀ l, Cell l → W →L[ℝ] sheet ε, (∀ l i, ‖A l i‖ ≤ H) ∧ A n = J := by
  let A : ∀ l, Cell l → W →L[ℝ] sheet ε := fun l =>
    if hl : n = l then hl ▸ J else 0
  have he : A n = J := dite_eq_left rfl
  refine ⟨A,fun l i => ?_,he⟩
  by_cases hl : n = l
  · subst l
    rw [he]
    exact hJ i
  rw [show A l = 0 from dite_eq_right hl]
  change ‖(0:W →L[ℝ] sheet ε)‖ ≤ H
  refine ContinuousLinearMap.opNorm_le_bound _ hH fun x => ?_
  change ‖(0:sheet ε)‖ ≤ H*‖x‖
  rw [norm_zero]
  exact mul_nonneg hH (norm_nonneg _)

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
