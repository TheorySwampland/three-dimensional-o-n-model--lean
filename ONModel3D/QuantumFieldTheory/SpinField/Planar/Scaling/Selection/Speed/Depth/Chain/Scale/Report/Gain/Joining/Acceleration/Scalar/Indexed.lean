module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Parallel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Sustain
import Mathlib.Tactic.Positivity

/-! Repeating the calibrated tower does not change either
the high sector estimate or the cost of its composite lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology


variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}

variable {M : ℕ} {b D γ L s r : ℝ} {d : Data E F}
    {P : AddSubgroup E} {Q : AddSubgroup F}


def indexed (d : Data E F) (ι : Type) : Data (Sheet ι E) (Sheet ι F) where
  Q j := repeatAlong id (d.Q j)
  S j := repeatAlong id (d.S j)
  A j := repeatAlong id (d.A j)
  R j := repeatAlong id (d.R j)
  J := repeatAlong id d.J
  project j x := lp.ext (funext fun i => d.project j (x i))
  start x := lp.ext (funext fun i => d.start (x i))
  right j x := lp.ext (funext fun i => d.right j (x i))

theorem indexed_lift (j : ℕ) (x : Sheet ι F) (i : ι) :
    (indexed d ι).lift j x i = d.lift j (x i) := by
  cases j <;> rfl

theorem indexed_bounds (ι : Type) (hC : 0 ≤ C) (hb : 0 < b) (hd : d.Bounds C b D γ) :
    (indexed d ι).Bounds C b D γ := by
  refine ⟨fun j => (Bundle.repeat_bound _ _).trans (hd.read j),
    fun j => (Bundle.repeat_bound _ _).trans (hd.insert j),?_,
    fun j => (Bundle.repeat_bound _ _).trans (hd.back j),?_⟩
  · intro j
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun x =>
      lp.norm_le_of_forall_le (by positivity) fun i => ?_
    rw [indexed_lift]
    exact (d.lift j).le_of_opNorm_le_of_le (hd.lift j)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)
  intro j x hx
  have hz (i : ι) : d.Q j (x i) = 0 := congrArg (fun v : Sheet ι F => v i) hx
  exact lp.norm_le_of_forall_le (by positivity) fun i =>
    (hd.high j (x i) (hz i)).trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x i) (by positivity))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
