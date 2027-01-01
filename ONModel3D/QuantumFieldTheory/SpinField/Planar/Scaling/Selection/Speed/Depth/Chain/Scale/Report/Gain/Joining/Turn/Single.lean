module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Add

/-! At a singleton support the two normal tests are exactly the pushforward comparison for local graphs. -/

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

open Support (toSingle toSlot single slot)
variable {x y : Mass F u}

theorem single_point (η : Wide) (w : Local F u) :
    toSingle r (Slot.point η w) = Support.point η (single r w) := by
  rw [toSingle,Slot.point,map_smul,N.reindex_dirac]
  rfl

theorem local_point (η : Wide) (w : Support.Fiber F u r {0}) :
    toSlot r (Support.point η w) = Slot.point η (slot w) := by
  rw [toSlot,Support.point,map_smul,N.reindex_dirac]
  rfl

theorem tested_reindex {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → B) (hf : Measurable f) {t : N B →L[ℝ] ℝ} (ht : Tested t) :
    Tested (t.comp (N.reindex f hf)) := by
  obtain ⟨T,hT⟩ := ht
  exact ⟨N.pre f hf T,fun z => hT _⟩

theorem Paired.slot {a b : Support.Space F u r {0}} (h : Paired η g a b) :
    Same η (Cube.push g (toSlot r a)) (toSlot r b) := by
  intro L ht hl
  refine h ((L.comp (Cube.push g)).comp (toSlot r)) (L.comp (toSlot r))
    (tested_reindex _ _ (Cube.tested_push g ht)) (tested_reindex _ _ ht) ?_
  intro z w he
  simp only [ContinuousLinearMap.comp_apply,local_point,Cube.push_point,map_smul,smul_eq_mul]
  apply congrArg (_ * ·)
  apply hl
  rw [Cube.turn,Cube.nodes]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
