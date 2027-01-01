module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Push

/-! Transport local measures across a scale. Price normalization
commutes with the spatial and signed action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Zoom

open Network Network.Flow
open Slot (Local Mass point)
open Letter.Period.Magnetic
open Initial (Tested)
open Recovery.Letter.Restart.Symmetry (Group3)
open Mark.Orbit (polarity)
open Symmetry

variable {κ : Type} {F : Frame κ} {u v : ℝ}
    (z : Zoom F u v) (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)

def move : Mass F u →L[ℝ] Mass F v :=
  N.push z.atom (z.ratio η) z.measurable (z.measurable_ratio η)
    (zero_le_one.trans (z.cost_one η)) (z.bound η hA hu)

theorem norm_move : ‖z.move η hA hu‖ ≤ z.cost η :=
  N.norm_push_le _ _ _ _ _ _

theorem move_point (w : Local F u) :
    z.move η hA hu (point η w) = point η (z.atom w) := by
  rw [point,map_smul,move,N.push_dirac,smul_smul,ratio,
    mul_div_cancel₀ _ (Slot.price_pos _ _ _).ne']
  rfl

theorem tested {T : Mass F v → ℝ} (ht : Tested T) :
    Tested (T ∘ z.move η hA hu) := by
  obtain ⟨P,hP⟩ := ht
  exact ⟨N.pull z.atom (z.ratio η) z.measurable (z.measurable_ratio η)
    (zero_le_one.trans (z.cost_one η)) (z.bound η hA hu) P,fun _ => hP _⟩

theorem same {x y : Mass F u} (hs : Turn.Same η x y) :
    Turn.Same η (z.move η hA hu x) (z.move η hA hu y) := by
  intro T ht hp
  refine hs (T.comp (z.move η hA hu)) (z.tested η hA hu ht) ?_
  intro a b hab
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,move_point,move_point]
  apply hp
  rw [atom,atom,Mark.Tree.nodes_scale,Mark.Tree.nodes_scale,hab]

theorem push (g : Group3) (x : Mass F u) :
    Cube.push g (z.move η hA hu x) = z.move η hA hu (Cube.push g x) := by
  apply N.ext
  intro P
  let f := (N.eval (Local F v)).flip P
  have hf : Tested f := ⟨P,fun _ => rfl⟩
  refine congrFun ((z.tested η hA hu (Cube.tested_push g hf)).ext_point η
    (Cube.tested_push g (z.tested η hA hu hf)) ?_) x
  intro w
  change f (Cube.push g (z.move η hA hu (point η w))) =
    f (z.move η hA hu (Cube.push g (point η w)))
  have he : Cube.turn g (z.atom w) = z.atom (Cube.turn g w) := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i => ?_)))
    change Cube.item g (Item.scale z.factor (w.val.2 i)) = Item.scale z.factor (Cube.item g (w.val.2 i))
    cases w.val.2 i <;> simp only [Cube.item,Item.scale,Sum.map_inl,Sum.map_inr,map_smul]
  have hp : polarity g.2 (z.atom w).val = polarity g.2 w.val := by
    apply Finset.prod_congr rfl
    intro i _
    let t (a : Item) := if a.marks = 0 then g.2.sign a.pin.2.2 else 1
    change t (Item.scale z.factor (w.val.2 i)) = t (w.val.2 i)
    cases w.val.2 i <;> rfl
  refine congrArg f ?_
  rw [move_point,Cube.push_point,Cube.push_point,map_smul,move_point,he,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Zoom
end
