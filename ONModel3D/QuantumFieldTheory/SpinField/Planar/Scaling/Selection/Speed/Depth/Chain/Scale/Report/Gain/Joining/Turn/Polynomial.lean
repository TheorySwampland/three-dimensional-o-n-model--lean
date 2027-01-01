module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Plain

/-! Every unordered-slot reading induces a linear functional on the formal magnetic words at a given price. -/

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

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Experiment.Price (action_plain plain_turn)
open Finset

variable {P : Mass F u →L[ℝ] ℝ}
    (hP : ∀ a b : Local F u, nodes a.val = nodes b.val → P (Slot.point η a) = P (Slot.point η b))

def bag (w : Flow.Family) := Finset.univ.val.map fun i => (w.2 i).pin

theorem plain_inl {x : Item} (hx : x.marks = 0) : Sum.inl x.pin = x := by
  cases x with
  | inl a => rfl
  | inr a => simp [Item.marks] at hx

theorem content {w : Flow.Family} (hp : Plain w) :
    nodes w = (bag w).toFinset.image Sum.inl := by
  have h : (bag w).toFinset = univ.image (fun i => (w.2 i).pin) := by
    ext
    simp [bag]
  rw [nodes,h,Finset.image_image]
  exact Finset.image_congr fun i _ => (plain_inl (hp i)).symm

def valueOn (P : Mass F u →L[ℝ] ℝ) (η : Wide) (v : Multiset Mark.Leg) :=
  if hv : ∃ w : Local F u, Plain w.val ∧ bag w.val = v then P (Slot.point η hv.choose) else 0

def form (P : Mass F u →L[ℝ] ℝ) (η : Wide) : Mark.Space ℝ →ₗ[ℝ] ℝ :=
  functional (valueOn P η)

include hP in
theorem form_word (w : Local F u) (hp : Plain w.val) :
    form P η (Mark.word ℝ w.val) = P (Slot.point η w) := by
  rw [form,Mark.word,functional_finset]
  have hv : ∃ x : Local F u, Plain x.val ∧ bag x.val = bag w.val := ⟨w,hp,rfl⟩
  change valueOn P η (bag w.val) = _
  rw [valueOn,dite_eq_left hv]
  apply hP
  rw [content hv.choose_spec.1,content hp,hv.choose_spec.2]

include hP in
theorem turned_word (g : Group3) (w : Local F u) (hp : Plain w.val) :
    form P η (Mark.Group.action ℝ g (Mark.word ℝ w.val)) =
      P (Cube.push g (Slot.point η w)) := by
  rw [action_plain g hp,map_smul,Cube.push_point,map_smul]
  exact congrArg (_ • ·) (form_word hP (Cube.turn g w) (plain_turn g hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
