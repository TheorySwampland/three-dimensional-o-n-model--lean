module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Contact

/-! A drift counts every physical point once and reports just the corresponding small ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Acceleration.Start.Local (budget budget_nonneg Row)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u v r B C K H c t : ℝ} {X Y U V : Finset Site} {a η θ : Wide}
    {w z : Flow.Family} {n m : ℕ} {i : Item} {x y : Site}

variable {L : ℝ → ℝ} {s : NNReal}

def drift (v : ℝ) (F : Frame κ) (u r : ℝ) (X : Finset Site)
    (e : Transfer.VectorSeries.Series L K s t) (hw : η.val < θ.val)
    (hK : 1 ≤ K) : Bare F u r X η θ K :=
  Slice.bare hw hK fun _ j => point v (Transfer.Drift.point F u r X (e.bound j))

theorem drift_eval (v : ℝ) (e : Transfer.VectorSeries.Series L K s t) (hw : η.val < θ.val)
    (hK : 1 ≤ K) (a : Wide) (j : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((drift v F u r X e hw hK).run a j w) f =
      ∑ m ∈ range w.val.1, if IsPoint w.val m then
        e.z j * f (atPoint v m w,w) else 0 := by
  refine (point_eval v (Transfer.Drift.point F u r X (e.bound j)) w f).trans
    (sum_congr rfl fun m _ => ?_)
  rw [Contact.PointRow.step]
  split
  · simp only [Transfer.Drift.point,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul,
      fixed_apply]
  rw [map_zero,_root_.zero_apply]

theorem drift_value (v : ℝ) (e : Transfer.VectorSeries.Series L K s t)
    (hw : η.val < θ.val) (hK : 1 ≤ K) (hf : Fit F) (a : Wide) (j : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    Slot.price F a.val w.val * N.eval _ ((drift v F u r X e hw hK).run a j w) f =
      ∑ i ∈ points w.val, e.z j * paid a f (report F u v r X i) w.val := by
  rw [drift_eval,mul_sum,← point_sum hf w.property.1]
  refine sum_congr rfl fun m _ => ?_
  split
  · rw [mul_left_comm]
    exact congrArg (e.z j * ·) (pay a f (atPoint v m w,w))
  rw [mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
