module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Crop

/-! Restriction to a smaller collar preserves the strong symmetry as an identity of normal tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Slot (ValidLocal Room)
open Acceleration.Menu (restrictLabel measurable_restrict clip clip_point Size Fits retained)
variable {v γ : ℝ}

theorem valid_of_nodes {x y : Local F u} (he : nodes x.val = nodes y.val)
    (hx : ValidLocal F v x.val) : ValidLocal F v y.val := by
  refine ⟨y.property.1,y.property.2.1,fun i => ?_⟩
  have hh : y.val.2 i ∈ nodes x.val := by rw [he]; exact Mark.Tree.mem_nodes.mpr ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := Mark.Tree.mem_nodes.mp hh
  rw [← hj]
  exact hx.2.2 j

theorem crop_acts {x y : Mass F u} (h : Same η (Cube.push g x) y) (v : ℝ) :
    Same η (Cube.push g (crop v x)) (crop v y) := by
  intro L ht hp
  have hL := crop_tested (u := u) ht
  have hP (a b : Local F u) (he : nodes a.val = nodes b.val) :
      L (crop v (Slot.point η a)) = L (crop v (Slot.point η b)) := by
    by_cases hv : ValidLocal F v a.val
    · rw [crop_point a hv,crop_point b (valid_of_nodes he hv)]
      exact hp _ _ he
    rw [crop_zero a hv,crop_zero b (mt (valid_of_nodes he.symm) hv)]
  have ha : Tested ((L.comp (Cube.push g)).comp (crop (u := u) v)) :=
    crop_tested (Cube.tested_push g ht)
  refine (congrFun (ha.ext_point η (Cube.tested_push g hL) ?_) x).trans (h _ hL hP)
  intro a
  change L (Cube.push g (crop v (Slot.point η a))) =
    L (crop v (Cube.push g (Slot.point η a)))
  rw [Cube.push_point,map_smul]
  by_cases hv : ValidLocal F v a.val
  · rw [crop_point a hv,crop_point _ (Cube.valid g hv),Cube.push_point]
    rfl
  have hw : ¬ValidLocal F v (Cube.turn g a).val := by
    intro hz
    have hh := Cube.valid g⁻¹ hz
    change ValidLocal F v (Cube.turn g⁻¹ (Cube.turn g a)).val at hh
    rw [Cube.turn_mul,inv_mul_cancel,Cube.turn_one] at hh
    exact hv hh
  rw [crop_zero a hv,crop_zero _ hw,map_zero,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
