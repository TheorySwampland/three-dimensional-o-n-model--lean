module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint.Core

/-! The exterior series includes a possible empty initial word, where the two measured integrals agree before removing any cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere

open Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Network.Flow.Frame (unit)
open Room (Avoids Region)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {i j : Fin F.ends.count}
    {n : ℕ} {c b : Fin 2} {y : Point 2}
    (hp : Slot.Placement F (1/3)) (hf : Fit F) (ha : Room.Ample F T F.bound)

open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Rigid (turning turned_item turned_point)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
variable {o : F.Tables} {d : ℕ} {E : F.Quantity o (Frame.Place d)}
    {W : Flow.Family → ℝ} {g : Group3}

open Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic (unpopulated)

theorem empty {w v : Flow.Family} (h : w.1 = 0)
    (he : (nodes w).image (Cube.item g) = nodes v) : w = v := by
  have hn : nodes w = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨k,_⟩ := Mark.Tree.mem_nodes.mp hx
    exact Nat.ne_of_gt (Fin.pos k) h
  exact unpopulated ((show nodes w = (nodes w).image (Cube.item g) by
    rw [hn,Finset.image_empty]).trans he) h

variable (he : E.weight = F.placed d) (hd : Respects T E W)
include hp hf ha hd

set_option maxHeartbeats 1300000 in
theorem exterior
    (hn : (nodes (F.lowWord i)).image (Cube.item g) = nodes (F.lowWord j)) (l : Fin d) :
    (F.tail T E he).form W (i,l) = polarity g.2 (F.lowWord i) * (F.tail T E he).form W (j,l) := by
  apply Tally.tail E he ha hf
  intro n
  let τ (k : Fin F.ends.count) (p : Flow.Sphere × ℕ) := pad (F.core' k p) p.1
  have hτ (k : Fin F.ends.count) : Measurable (τ k) :=
    measurable_pad.comp ((F.measurable_core' k).prodMk measurable_fst)
  by_cases hz : (F.core' i (unit,n)).1 = 0
  · have h := empty hz (Endpoint.core_nodes n hn)
    rw [Endpoint.core_empty g hz,one_mul]
    exact same E he (F.core' i) (F.measurable_core' i) (F.beyond T id 1)
      (F.measurableSet_beyond T measurable_id 1) (τ i) (hτ i) (F.core' j)
      (F.measurable_core' j) (τ j) (hτ j) T.fine (unit,n) l h (congrArg (pad · unit) h)
  have hi := outside hp hf ha i n
  have hj := outside hp hf ha j n
  have hk : (nodes (F.core' i (unit,n))).image (turning g).item =
      nodes (F.core' j (unit,n)) := by
    rw [turned_item]
    exact Endpoint.core_nodes n hn
  rw [← Endpoint.core_sign g F i n]
  exact transfer E he (F.core' i) (F.measurable_core' i) (F.beyond T id 1)
    (F.measurableSet_beyond T measurable_id 1) (τ i) (hτ i) (F.core' j)
    (F.measurable_core' j) (τ j) (hτ j) (a := (unit,n)) (b := (unit,n)) l (turning g)
    hz hk hi hj (beyond _ (origin g)) (fun _ h => outside_avoids hp hf ha i h)
    (fun y hy => hd _ hi.proper hj.proper hk y hy l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere
end
