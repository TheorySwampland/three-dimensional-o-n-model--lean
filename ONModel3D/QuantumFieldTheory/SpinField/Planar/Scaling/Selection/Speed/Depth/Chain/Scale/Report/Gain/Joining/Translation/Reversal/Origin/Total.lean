module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Absolute

/-! Sum the full signed history first. The terminal identity needs the continued measurement only on actual initial rows, with no global lower bound on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

def gathered (D : Record F W η θ B X) (x : ℕ → N W) (t : ℝ) :=
  ∑' n, t^n • D.reverse x n

theorem gather (hd : D.closed) (hs : D.Scaled T) (hv : D.Velocity T)
    (hx : HasSum (fun n => t^n * N.eval _ (x n) (T θ 0)) z)
    (ha : Summable (diagonals T η (D.reverse x) t))
    (hr : Summable fun n => ‖t^n • D.reverse x n‖)
    (f : Table.Map W)
    (he : ∀ n, continuation T η (D.reverse x n) t = α * ↑(N.eval _ (D.reverse x n) f)) :
    (z:ℂ) = α * ↑(N.eval _ (D.gathered x t) f) := by
  have h : HasSum (fun n => t^n * N.eval _ (D.reverse x n) f)
      (N.eval _ (D.gathered x t) f) := by
    refine (hr.of_norm.hasSum.mapL ((N.eval _).flip f)).congr_fun fun n => ?_
    rw [ContinuousLinearMap.flip_apply,map_smul,_root_.smul_apply,smul_eq_mul]
  exact (paired_sum hd hs hv hx ha f he).unique
    ((Complex.hasSum_ofReal.mpr h).mul_left α)

theorem gather_measured (hd : D.closed) (hs : D.Scaled T) (hv : D.Velocity T)
    (hx : HasSum (fun n => t^n * N.eval _ (x n) (T θ 0)) z)
    (hr : Summable fun n => ‖t^n • D.reverse x n‖)
    (ht : Summable fun n => ‖t^n • T η n‖)
    (f : Table.Map W)
    (he : ∀ y, continuation T η y t = α * ↑(N.eval _ y f)) :
    (z:ℂ) = α * ↑(N.eval _ (D.gathered x t) f) :=
  gather hd hs hv hx (summable_pair hr ht) hr f (fun _ => he _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
