module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Push
import Mathlib.Tactic.Linarith

/-! Translate a local graph inside the parent cell. Extend
the map by the identity outside its domain to obtain a
contraction on the whole space of normal measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift

open Network.Flow Network.Flow.Slot MeasureTheory
open QFTInfra.Foundation (Point radius)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (translate shift measurable_translate translate_price
  center_shift first_shift last_shift hole_shift)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    {h : Room F u η γ} {b : Point 2}

theorem valid {w : Network.Flow.Family} (hw : ValidLocal F u w)
    (hs : ∀ i, ‖(w.2 i).center‖ + F.protect * (w.2 i).last F.ratio.val < u-‖b‖) :
    ValidLocal F u (translate b w) := by
  refine ⟨?_,?_,fun i => ?_⟩
  · intro i j hij
    change Free _ _ (Letter.Period.Magnetic.Placement.shift b (w.2 i)) (Letter.Period.Magnetic.Placement.shift b (w.2 j))
    simpa only [Free,Apart,Network.Flow.Within,center_shift,last_shift,hole_shift,add_sub_add_right_eq_sub]
      using hw.1 hij
  · intro i
    change F.period ^ F.octave (Letter.Period.Magnetic.Placement.shift b (w.2 i)).first = (Letter.Period.Magnetic.Placement.shift b (w.2 i)).first
    rw [first_shift]
    exact hw.2.1 i
  change ‖(Letter.Period.Magnetic.Placement.shift b (w.2 i)).center‖ + F.protect * (Letter.Period.Magnetic.Placement.shift b (w.2 i)).last F.ratio.val < u
  rw [center_shift,last_shift]
  linarith only [hs i,norm_add_le (w.2 i).center b]

def image (b : Point 2) (x : Local F u) : Network.Flow.Family :=
  if ValidLocal F u (translate b x.val) then translate b x.val else x.val

theorem valid_image (b : Point 2) (x : Local F u) : ValidLocal F u (image b x) := by
  unfold image
  split
  · assumption
  exact x.property

def label (b : Point 2) (x : Local F u) : Local F u := ⟨image b x,valid_image b x⟩

theorem measurable (b : Point 2) : Measurable (label (F := F) (u := u) b) := by
  have ht : Measurable (fun x : Local F u => translate b x.val) :=
    (measurable_translate b).comp measurable_subtypeVal
  have he := ht (measurableSet_validLocal F u)
  exact (ht.ite he measurable_subtypeVal).subtype_mk

def move (b : Point 2) : Mass F u →L[ℝ] Mass F u := N.reindex _ (measurable b)

theorem norm_le (b : Point 2) : ‖move (F := F) (u := u) b‖ ≤ 1 :=
  N.norm_reindex_le _ (measurable b)

theorem point_move (x : Local F u) (η : Wide) (b : Point 2) :
    move b (point η x) = point η (label b x) := by
  have he : Network.Flow.Slot.price F η.val (label b x).val = Network.Flow.Slot.price F η.val x.val := by
    change Network.Flow.Slot.price F η.val (image b x) = _
    unfold image
    split
    · exact translate_price _ _ _ _
    rfl
  rw [move,point,point,map_smul,N.reindex_dirac,he]
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift
end
