module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop

/-! Translate a seed from the origin to its registered site with no change in price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


open Letter.Period.Magnetic.Placement (translate translate_price center_shift last_shift
  first_shift hole_shift shift measurable_translate)
open Stress.Fixed.Construction.Mesh.Root (embed)

def relocate (x : Site) (w : Fiber F u r {0}) : Fiber F u r {x} := by
  let b := r • embed x
  refine ⟨translate b w.val,?_,?_,?_⟩
  · intro i j hij
    change Free F.protect F.ratio.val (Letter.Period.Magnetic.Placement.shift b (w.val.2 i)) (Letter.Period.Magnetic.Placement.shift b (w.val.2 j))
    simpa only [Free,Apart,Within,center_shift,last_shift,hole_shift,add_sub_add_right_eq_sub]
      using w.property.1 hij
  · intro i
    change F.period ^ F.octave (Letter.Period.Magnetic.Placement.shift b (w.val.2 i)).first = (Letter.Period.Magnetic.Placement.shift b (w.val.2 i)).first
    rw [first_shift]
    exact w.property.2.1 i
  · intro i
    refine ⟨x,Finset.mem_singleton_self _,?_⟩
    change ‖(Letter.Period.Magnetic.Placement.shift b (w.val.2 i)).center - b‖ +
      F.protect * (Letter.Period.Magnetic.Placement.shift b (w.val.2 i)).last F.ratio.val < u
    rw [center_shift,last_shift,add_sub_cancel_right]
    exact (Support.origin.mp w.property).2.2 i

theorem measurable_relocate (x : Site) :
    Measurable (relocate (F := F) (u := u) (r := r) x) :=
  ((measurable_translate _).comp measurable_subtypeVal).subtype_mk

def move (F : Frame κ) (u r : ℝ) (x : Site) :
    Space F u r {0} →L[ℝ] Space F u r {x} :=
  N.reindex (relocate x) (measurable_relocate x)

theorem move_bound (x : Site) : ‖move F u r x‖ ≤ 1 := N.norm_reindex_le _ _

theorem move_point (x : Site) (w : Fiber F u r {0}) :
    move F u r x (point η w) = point η (relocate x w) := by
  rw [move,point,map_smul,N.reindex_dirac,point]
  exact congrArg (fun c : ℝ => c • N.dirac (relocate x w)) (translate_price _ _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
