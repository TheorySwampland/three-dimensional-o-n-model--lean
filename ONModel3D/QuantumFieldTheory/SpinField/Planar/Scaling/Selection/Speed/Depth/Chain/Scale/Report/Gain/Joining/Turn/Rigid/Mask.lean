module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Validity

/-! Replace a positioned observable by its restriction to the actual valid record. Localization proves that the response is unchanged at every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Recovery.Letter.Restart.Symmetry (site)
open Acceleration.Start (Token tag chart)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare valid measurable_valid)
open Precision.Seed.Bare (track)
open Turn.Seed (Match RowTest)
open Network.Flow.Mark.Tree (mem_nodes)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open MeasureTheory
variable {X Y : Finset Site} {u r c : ℝ} {a : Wide} {g : Group3}
    {x : Token F u r X} {y : Token F u r Y}
    {f : Table.Map (Site × Fiber F u r X)} {h : Table.Map (Site × Fiber F u r Y)}
    (e : X.image (site g.1) = Y) (hx : Match g x y) (ht : RowTest a g x y f h)
set_option maxHeartbeats 800000

open Scaling.Selection.Letter.Period.Magnetic (N)

def enabled (x : Token F u r X) (p : Site × Fiber F u r X) : ℝ :=
  if p.2 ∈ valid (track (tag x) p).1 then 1 else 0

theorem enabled_bound (x : Token F u r X) (p : Site × Fiber F u r X) :
    |enabled x p| ≤ 1 := by
  unfold enabled
  split <;> norm_num

theorem enabled_measurable (x : Token F u r X) : Measurable (enabled x) := by
  refine measurable_from_prod_countable_right fun z => ?_
  exact Measurable.ite (measurable_valid (if z ∈ X then insert z (tag x) else tag x))
    measurable_const measurable_const

def masked (x : Token F u r X) (f : Table.Map (Site × Fiber F u r X)) :=
  N.pull id (enabled x) measurable_id (enabled_measurable x) zero_le_one (enabled_bound x) f

theorem masked_apply (x : Token F u r X) (f : Table.Map (Site × Fiber F u r X))
    (p : Site × Fiber F u r X) :
    masked x f p = if p.2 ∈ valid (track (tag x) p).1 then f p else 0 := by
  rw [masked,N.pull_apply,id_eq,enabled,ite_mul,one_mul,zero_mul]

theorem masked_eval {η θ : Wide} {D : Bare F u r X η θ B} (hd : D.Located)
    (x : Token F u r X) (f : Table.Map (Site × Fiber F u r X)) (a : Wide) (j : ℕ) :
    N.eval _ (D.run a j (chart x)) (masked x f) = N.eval _ (D.run a j (chart x)) f := by
  rw [← sub_eq_zero,← map_sub]
  refine hd a j x _ fun p hp => ?_
  change masked x f p - f p = 0
  rw [masked_apply,ite_eq_left hp,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
