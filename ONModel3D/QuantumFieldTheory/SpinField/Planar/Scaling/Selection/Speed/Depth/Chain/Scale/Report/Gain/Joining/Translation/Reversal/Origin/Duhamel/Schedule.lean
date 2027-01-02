module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Integral

/-! The contribution from one seed degree depends only on the insertion count. Lowering to the terminal price removes the choice of the larger width schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (splitAt sign)
open Acceleration.Start (width width_lower width_upper)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B : ℝ}
    {D : Record F W η θ B X} {T U : Reading W} {x : ℕ → N W} {t z : ℝ} {m n : ℕ}

def endpoint (D : Record F W η θ B X) (x : ℕ → N W) (l k i : ℕ) :=
  D.exit k k (D.history x k l k i)

def partRead (D : Record F W η θ B X) (T : Reading W) (x : ℕ → N W) (l m : ℕ) :=
  splitAt m fun k j => sign k * splitAt j fun i q =>
    N.eval W (endpoint D x l k i) (T η q)

theorem scheduled (hd : D.closed) (hs : D.Scaled T) (x : ℕ → N W) (l : ℕ) (hm : m ≤ n) :
    partRead D T x l m = signed (D.evaluate T n) (D.history x n l) m := by
  refine Precision.Shuffle.congr fun k j h => congrArg (sign k * ·) ?_
  refine Precision.Shuffle.congr fun i q _ => ?_
  rw [endpoint,← D.exit_history x hd (show k ≤ n by omega) le_rfl,
    D.exit_read hs]

theorem part_zero (hs : D.Scaled T) (x : ℕ → N W) (l : ℕ) :
    partRead D T x l 0 = N.eval _ (x l) (T θ 0) := by
  simp only [partRead,splitAt,Nat.zero_add,Nat.sub_zero,sum_range_one,sign,pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,one_mul,endpoint,D.exit_read hs,history,↓reduceIte,evaluate,
    LinearMap.coe_mk,AddHom.coe_mk,Acceleration.Start.width_zero]

theorem part_succ (hd : D.closed) (hs : D.Scaled T) (hu : D.Scaled U)
    (hv : Difference D T U) (x : ℕ → N W) (l m : ℕ) :
    partRead D T x l (m+1) = -(partRead D U x l m / ((m+1:ℕ):ℝ)) := by
  have hp : Precision.Shuffle.follows (m+1) (D.operation (m+1)) (D.history x (m+1) l) :=
    fun _ _ _ => rfl
  rw [scheduled hd hs x l (le_refl _),scheduled hd hu x l (Nat.le_succ m),← neg_div,
    eq_div_iff (Nat.cast_pos.mpr (Nat.succ_pos m)).ne',mul_comm]
  exact (forced hs hu hv (m+1)).integrate hp (Nat.lt_succ_self m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
