module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column.Coefficient

/-! Sum the newly added signs against the actual Taylor coefficient.
An entire arm with its depth discount is one unsigned column test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward

open Finset
open scoped Classical

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (Group3 Signed site point_linear point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber)
open Acceleration.Start.Local (region region_measurable)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open scoped Classical

variable {κ : Type} {F : Frame κ} {X Y : Finset Site} {g : Group3}
    {u r U T b : ℝ} {η θ : Wide}

open Acceleration.Start (Token tag chart)
open Precision.Seed (valid)
open Precision.Seed.Bare (track)
open Recovery.Letter.Restart.Symmetry (embed_site)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Turn.Seed (Match RowTest tracked)
open Acceleration.Support (Carrier)

variable {x : Token F u r X} {y : Token F u r Y}
    (e : X.image (site g.1) = Y) (h : Match g x y)

variable {f : Table.Map (Site × Fiber F u r X)} {v : Table.Map (Site × Fiber F u r Y)}
    (hv : RowTest η g x y f v)

open Acceleration.Start.Local (Placement tone added output branch vacant restrictDensity density Row)
open Acceleration.Start.Local renaming site → tile
variable (p : Placement F u r U T b)
    {z : Space} {c : ℝ} {i : Fin F.ends.count} {n : ℕ}

include e h hv p

theorem arms (hc : 1 ≤ c) {a : Fin F.ends.count → ℝ} (ha : Column.uniform F a) :
    Slot.price F η.val (chart x).val * (∑ i, a i * ∑' n, arm η T b hc x f i n) =
      polarity g.2 (chart x).val *
        (Slot.price F η.val (chart y).val * (∑ i, a i * ∑' n, arm η T b hc y v i n)) := by
  let V := fun S => ∑' n, response η T b c y v S n
  calc
    _ = polarity g.2 (chart x).val *
        ∑ i, a i * (polarity g.2 (F.lowWord i) * V ((nodes (F.lowWord i)).image (Cube.item g))) := by
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm,mul_left_comm (polarity g.2 (chart x).val)]
      refine congrArg (a i * ·) ?_
      rw [← mul_assoc (polarity ..)]
      unfold V
      rw [← tsum_mul_left,← tsum_mul_left]
      exact tsum_congr (left_arm e h hv p hc i)
    _ = _ := by
      rw [ha g V]
      refine congrArg _ ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm (Slot.price ..)]
      refine congrArg (a i * ·) ?_
      conv_rhs => rw [← tsum_mul_left]
      exact tsum_congr fun n => (right_arm e h hv p hc i n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
