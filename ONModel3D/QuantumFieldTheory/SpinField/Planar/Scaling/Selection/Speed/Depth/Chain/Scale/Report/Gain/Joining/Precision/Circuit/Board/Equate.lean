module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Glue

/-! Testing a single input against its true neighbors preserves exterior equivalence after inserting arbitrary signed measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000

def EqualAt (η : Wide) (o : F.Tables) (a b : Space F u r X) : Prop :=
  ∀ (O : Family) (T : Space F u r X →L[ℝ] ℝ), Separation F u r X O →
    Reading η o O T → T a = T b

theorem refl (a : Space F u r X) : EqualAt η o a a := fun _ _ _ _ => rfl

namespace RoomFor

variable (h : RoomFor r u v w X Y Z) (hA : 1 ≤ F.protect)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    {T : Space F w r Z →L[ℝ] ℝ} (ht : Reading η o O T) (ho : Separation F w r Z O)

include hA hi ht ho in
theorem view (a : Fiber F u r X) (b : Fiber F v r Y) :
    T (h.glue η (Support.point η a) (Support.point η b)) =
    Flow.value F.cost F.period_pos o η.width (Flow.join (Flow.join O b.val) a.val) := by
  rw [h.point,ht.point]
  refine hi (0,⟨1,one_pos⟩) _ _ (ho.join hA (h.joined (a,b)))
    ((h.outside hA ho b).join hA a) ?_
  change (nodes (Flow.join O (Flow.join a.val b.val))).image _ = _
  simp only [Exterior.act_identity,image_id,nodes_join]
  rw [union_assoc,union_comm (nodes b.val) (nodes a.val)]

include hA hi ht ho in
theorem view' (a : Fiber F u r X) (b : Fiber F v r Y) :
    T (h.glue η (Support.point η a) (Support.point η b)) =
    Flow.value F.cost F.period_pos o η.width (Flow.join (Flow.join O a.val) b.val) := by
  rw [h.point,ht.point]
  refine hi (0,⟨1,one_pos⟩) _ _ (ho.join hA (h.joined (a,b)))
    ((h.swap.outside hA ho a).join hA b) ?_
  change (nodes (Flow.join O (Flow.join a.val b.val))).image _ = _
  simp only [Exterior.act_identity,image_id,nodes_join,union_assoc]

def lens (η : Wide) (T : Space F w r Z →L[ℝ] ℝ) (b : Space F v r Y) :
    Space F u r X →L[ℝ] ℝ :=
  (T.comp (h.fuse η)).comp (N.product.flip b)

theorem lens_apply (a : Space F u r X) (b : Space F v r Y) :
    h.lens η T b a = T (h.glue η a b) := by
  rw [lens,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rfl

include hA hi ht ho in
theorem left_view (y : Fiber F v r Y) :
    Reading η o (Flow.join O y.val) (h.lens η T (Support.point η y)) := by
  constructor
  · have ht' := Parent.tested_left (h.tested η ht.tested) (Support.point η y)
    obtain ⟨f,hf⟩ := ht'
    exact ⟨f,fun a => (h.lens_apply a _).trans (hf a)⟩
  exact fun x => (h.lens_apply _ _).trans (h.view hA hi ht ho x y)

variable {a a' : Space F u r X} {b b' : Space F v r Y}

include hA hi in
theorem left_eq (ha : EqualAt η o a a') (b : Space F v r Y) :
    EqualAt η o (h.glue η a b) (h.glue η a' b) := by
  intro O T ho ht
  have hh := h.tested η ht.tested
  refine congrFun (Parent.on_points η (Parent.tested_right hh a)
    (Parent.tested_right hh a') ?_) b
  intro y
  have he := ha _ _ (h.outside hA ho y) (h.left_view hA hi ht ho y)
  rw [h.lens_apply,h.lens_apply] at he
  exact he

include hA hi in
theorem right_eq (a : Space F u r X) (hb : EqualAt η o b b') :
    EqualAt η o (h.glue η a b) (h.glue η a b') := by
  intro O T ho ht
  have hh := h.tested η ht.tested
  refine congrFun (Parent.on_points η (Parent.tested_left hh b)
    (Parent.tested_left hh b') ?_) a
  intro x
  exact hb _ ((T.comp (h.fuse η)).comp (N.product (Support.point η x)))
    (h.swap.outside hA ho x) ⟨Parent.tested_right hh _,fun y => h.view' hA hi ht ho x y⟩

include hA hi in
theorem congr (ha : EqualAt η o a a') (hb : EqualAt η o b b') :
    EqualAt η o (h.glue η a b) (h.glue η a' b') :=
  fun O T ho ht => (h.left_eq hA hi ha b O T ho ht).trans (h.right_eq hA hi a' hb O T ho ht)

end RoomFor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
