module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Estimate.Capacity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use interior nodes small enough for the derivative comparison and pay the complete scalar interpolation cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate

open Filter Asymptotics
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet (PositiveScale window)
open Actual.Ancestor.Shift.Scale (Rapid)
open Real (exp)
open scoped Topology

variable {l : Filter ℕ} {α y : ℕ → ℝ} {U V : ℕ → ℕ} {d : ℝ} {n : ℕ}

open Actual.Overlap.Interpolation (price)

variable {i k M : ℕ}

theorem node {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    (hx : ‖x‖ ≤ 1) (hi : i ∈ Finset.range (n+1)) :
    ‖(step n*i) • x‖ ≤ 1/2 := by
  have hu := step_pos n
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ step n*i)]
  refine (mul_le_of_le_one_right (by positivity) hx).trans ?_
  rw [step,inv_mul_le_iff₀ (by positivity),mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,mul_one]
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
    (le_add_of_nonneg_right zero_le_one)

theorem payment (hy : PositiveScale l y) (ha : PositiveScale l α)
    (hfast : Rapid l α y) (hk : 16*i+1 < k) (n M : ℕ) :
    ∀ᶠ s in l, Overlap.Interpolation.price n i * y s^k ≤ (y s^16*step (n^2))^i * α s^M := by
  have hu := step_pos (n^2)
  let C := Overlap.Interpolation.price n i / (step (n^2))^i
  filter_upwards [Residual.absorb_nat hy hk C,hfast M (Nat.cast_nonneg _),ha.pos,hy.pos]
    with s hs hfast ha hy
  have he := hfast.2.trans (Lattice.accuracy ha M)
  unfold C at hs
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hu _),pow_succ] at hs
  refine hs.trans ?_
  rw [mul_pow,← pow_mul,mul_right_comm _ _ (α s^M)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end
