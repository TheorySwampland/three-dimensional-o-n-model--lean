module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coordinates

/-! Translate the printed front action into the action on unordered local masses for every vector of coordinates. -/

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

open Eliminate (low)
open Coordinate (chart)
open Experiment.Price (rotate rotate_apply)
variable [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    (c : Slot.Placement F u)
    (hc : Mark.Group.Band.Covariant sp e (Mark.column F ℝ))

include hP in
theorem form_column (b : κ → ℝ) :
    form P η (Mark.fill (Mark.column F ℝ) b) = P (c.column η b) := by
  rw [c.column_apply,Mark.fill_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,Mark.column,map_sum,map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Algebra.algebraMap_self,RingHom.id_apply,map_smul,map_smul]
  exact congrArg (_ • ·) (form_word hP ⟨_,c.localWord j⟩ (F.lowWord_plain j))

include hP in
theorem rotated_column (g : Group3) (b : κ → ℝ) :
    form P η (Mark.Group.action ℝ g (Mark.fill (Mark.column F ℝ) b)) =
      P (Cube.push g (c.column η b)) := by
  simp only [c.column_apply,Mark.fill_apply,Mark.column,map_sum,map_smul,
    Algebra.algebraMap_self,RingHom.id_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (b i • ·) (Finset.sum_congr rfl fun j _ =>
    congrArg (_ • ·) (turned_word hP g ⟨_,c.localWord j⟩ (F.lowWord_plain j)))

theorem fixed_column {b : κ → ℝ} (hb : Experiment.Price.Fixed F b) :
    Fixed η (c.column η b) := by
  intro g L _ hl
  rw [← rotated_column hl c,← form_column hl c,hb g]

include hc in
theorem column (g : Group3) (b : κ → ℝ) :
    Same η (Cube.push g (c.column η b)) (c.column η (rotate sp e g b)) := by
  intro L _ hl
  rw [← rotated_column hl c,← form_column hl c]
  refine congrArg (form L η) ?_
  obtain ⟨v,rfl⟩ := (chart e).surjective b
  rw [rotate_apply,ContinuousLinearEquiv.symm_apply_apply]
  simpa only [Mark.fill_apply,Coordinate.component,Algebra.algebraMap_self,
    RingHom.id_apply] using hc.expand g v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
