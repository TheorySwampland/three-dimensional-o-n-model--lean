module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Assignment

/-! Join the occupied and stationary parts of the same letter assignment. The normal tests read the two independent factors in order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked


open Finset
open scoped Classical
open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)
open Precision.Seed (Bare Mark)
open Precision.Seed.Bare (track)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
    {n k : ℕ}

open Support (Space)
open Letter.Period.Magnetic.Initial (Tested)
open Precision.Seed.Append (measurable_append measurable_ratio ratio_le)
variable {X' Y' : Finset Site}

open Letter.Period.Magnetic.Recovery.Full (polarity_join)

private theorem at_smul {Ω : Type} [MeasurableSpace Ω] (c : ℝ) (f : Table.Map Ω) (x : Ω) :
    (c • f) x = c * f x := rfl

def slice (θ : Wide) (hr : 0 < r) (hu : r/2 ≤ u) (hx : X' ⊆ X)
    (f : Table.Map (Fiber F u r X)) (i : Fiber F (r/2) r X') :=
  Slot.price F θ.val i.val • N.slice i
    (N.pull (Precision.Seed.Append.append hr hu hx) (Precision.Seed.Append.ratio θ)
      (measurable_append hr hu hx) (measurable_ratio θ) zero_le_one (ratio_le θ) f)

theorem slice_value (hr : 0 < r) (hu : r/2 ≤ u) (hx : X' ⊆ X)
    (f : Table.Map (Fiber F u r X)) (i : Fiber F (r/2) r X')
    (k : Fiber F (r/2) r (X \ X')) :
    Slot.price F θ.val k.val * slice θ hr hu hx f i k =
      Slot.price F θ.val (Flow.join i.val k.val) * f (Precision.Seed.Append.append hr hu hx (i,k)) := by
  rw [slice,at_smul,N.slice_apply,N.pull_apply,← mul_assoc,
    ← mul_assoc,Precision.Seed.Append.ratio]
  rw [mul_comm (Slot.price F θ.val k.val),
    mul_div_cancel₀ _ (mul_ne_zero (Slot.price_pos ..).ne' (Slot.price_pos ..).ne')]

set_option maxHeartbeats 1500000 in
theorem combine (hr : 0 < r) (hu : r/2 ≤ u) (hx : X' ⊆ X) (hy : Y' ⊆ Y)
    {x : Space F (r/2) r X'} {x' : Space F (r/2) r Y'}
    {y : Space F (r/2) r (X \ X')} {y' : Space F (r/2) r (Y \ Y')}
    (h : Paired θ g x x') (h' : Paired θ g y y') :
    Paired θ g (Precision.Seed.Append.extend θ hr hu hx y x) (Precision.Seed.Append.extend θ hr hu hy y' x') := by
  refine Turn.Seed.paired_iff.mpr fun f v hv => ?_
  simp only [Precision.Seed.Append.extend,ContinuousLinearMap.comp_apply,
    Precision.Seed.Append.move,N.eval_push,N.eval_right]
  refine Turn.Seed.paired_iff.mp h _ _ fun i j hij => ?_
  rw [N.average_apply,N.average_apply]
  have he : N.eval _ y (slice θ hr hu hx f i) =
      N.eval _ y' (polarity g.2 i.val • slice θ hr hu hy v j) := by
    refine Turn.Seed.paired_iff.mp h' _ _ fun k l hkl => ?_
    rw [slice_value,at_smul,mul_left_comm (Slot.price ..),
      slice_value,mul_left_comm (polarity g.2 k.val)]
    have hh := hv (Precision.Seed.Append.append hr hu hx (i,k))
      (Precision.Seed.Append.append hr hu hy (j,l)) (by
        change (nodes (Flow.join i.val k.val)).image _ = nodes (Flow.join j.val l.val)
        rw [Mark.Tree.nodes_join,Mark.Tree.nodes_join,image_union,hij,hkl])
    change _ = polarity g.2 (Flow.join i.val k.val) * _ at hh
    rw [polarity_join,mul_assoc] at hh
    exact hh
  simp only [slice,map_smul,smul_eq_mul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked
end
