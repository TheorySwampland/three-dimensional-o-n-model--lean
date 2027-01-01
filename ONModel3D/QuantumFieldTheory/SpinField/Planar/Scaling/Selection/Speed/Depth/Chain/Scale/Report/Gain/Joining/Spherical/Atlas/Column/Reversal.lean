module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Multi
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed

/-! Internal reversal commutes with placement of finitely many boxes.
The pointwise identity extends one normal argument at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Slot (Local Mass point)
open QFTInfra.Foundation (Point)
open Packing (Points cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest IsUnitBumpAt)
open MeasureTheory Filter
open scoped Topology Classical

namespace Column
variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}

open Mark (negative)
open Mark.Orbit (push pull polarity push_point)
open Finset


open Placement (Layout stack)
open Spherical.Projection.Coordinate (turn_neg)
variable {n : ℕ}

theorem separate_ext (η : Wide) {f g : (Fin n → Mass F u) → ℝ}
    (hf : Separate f) (hg : Separate g)
    (h : ∀ x : Fin n → Local F u, f (fun i => point η (x i)) = g (fun i => point η (x i))) :
    f = g := by
  let _ : Nonempty (Local F u) := ⟨⟨Placement.empty,Placement.valid_empty F u⟩⟩
  funext Y
  apply sub_eq_zero.mp
  refine replace_all (f := fun y => f y - g y) (P := fun r => r = 0)
    (v := Y) (w := fun _ y => point η y) ?_ (fun y => sub_eq_zero.mpr (h y))
  intro X i he
  exact sub_eq_zero.mpr (congrFun ((hf X i).ext_point η (hg X i)
    (fun y => sub_eq_zero.mp (he y))) (Y i))

theorem stacked_sign (w : Fin n → Flow.Family) :
    polarity negative (stack w) = ∏ i, polarity negative (w i) := by
  induction n with
  | zero => rw [prod_of_isEmpty]; exact prod_of_isEmpty (ι := Fin 0) _
  | succ n ih =>
    rw [stack,Fin.prod_univ_succ,← ih]
    rw [polarity,polarity,polarity,Flow.join,Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]

theorem boxes_sign (B : Placement.Layout F u u n) (x : Fin n → Local F u) :
    polarity negative (B.assemble x).val = ∏ i, polarity negative (x i).val := by
  rw [Placement.Layout.assemble,stacked_sign]
  refine prod_congr rfl fun i _ => ?_
  unfold polarity
  refine prod_congr (show _ = (univ : Finset (Fin (x i).val.1)) from rfl) fun j _ => ?_
  have he : ((B.families x i).2 j).marks = ((x i).val.2 j).marks := by
    change (Placement.shift (B.center i) (Item.scale (B.scale i) ((x i).val.2 j))).marks = _
    rw [Placement.marks_shift,Item.marks_scale]
  rw [he]
  rfl

theorem product_sign (η : Wide) (B : Placement.Layout F u u n) (h : 1 ≤ F.protect)
    (hu : u < 1/2) (Y : Fin n → Mass F u) :
    push negative (B.product η h hu Y) = B.product η h hu (fun i => push negative (Y i)) := by
  apply N.ext
  intro L
  rw [Mark.Orbit.eval_push]
  have hr : Separate (fun x : Fin n → Mass F u =>
      N.eval _ (B.product η h hu (fun i => push negative (x i))) L) := by
    intro x i
    obtain ⟨K,hK⟩ := product_tested B η h hu (fun j => push negative (x j)) i L
    refine ⟨pull negative K,fun Z => ?_⟩
    have he : (fun j => push negative (Function.update x i Z j)) =
        Function.update (fun j => push negative (x j)) i (push negative Z) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    dsimp only
    rw [he]
    exact (hK _).trans (Mark.Orbit.eval_push ..)
  refine congrFun (separate_ext η (f := fun x => N.eval _ (B.product η h hu x) (pull negative L))
    (fun x i => product_tested B η h hu x i (pull negative L))
    hr ?_) Y
  intro x
  rw [B.product_point,← Mark.Orbit.eval_push,push_point,turn_neg,boxes_sign]
  simp only [push_point,turn_neg]
  rw [(B.product η h hu).map_smul_univ (fun i => polarity negative (x i).val)
    (fun i => point η (x i)),B.product_point]

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
