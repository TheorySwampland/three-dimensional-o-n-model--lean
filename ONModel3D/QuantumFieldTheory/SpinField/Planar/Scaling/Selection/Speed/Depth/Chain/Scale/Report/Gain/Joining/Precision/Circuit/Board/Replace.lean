module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Neutral

/-! Replace every independently tested component inside a common product. No restriction is imposed on the other signed factors. -/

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
open Function (update update_self update_of_ne)
open Exterior (Separate)
variable {n : ℕ} {P : Fin n → Finset Site} {L : Layout F u u r r P X}
    (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {T : Space F u r X →L[ℝ] ℝ} (hT : Reading η o O T)
    (hO : Separation F u r X O) (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

namespace Neutral
variable (h : Neutral L)

include h hT hO hi in
theorem view (a : ∀ i, Fiber F u r (P i)) (i : Fin n) :
    Reading η o (Flow.join O (residue L a i).val)
      (T.comp ((L.product η hA hu).toContinuousLinearMap (fun j => Support.point η (a j)) i)) := by
  refine ⟨Turn.tested_slot L η hA hu hT.tested _ _,fun b => ?_⟩
  have he : update (fun j => Support.point η (a j)) i (Support.point η b) =
      fun j => Support.point η (update a i b j) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    simp [hj]
  rw [ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.toContinuousLinearMap_apply,he,
    Layout.product_point,hT.point]
  refine hi (0,⟨1,one_pos⟩) _ _ (hO.join hA (L.assemble (update a i b)))
    ((h.outside hA hO a i).join hA b) ?_
  simp only [Exterior.act_identity,image_id,nodes_join,h.insert_nodes,union_assoc]

include h hi in
theorem replace {a b : ∀ i, Space F u r (P i)}
    (he : ∀ i, EqualAt η o (a i) (b i)) :
    EqualAt η o (L.product η hA hu a) (L.product η hA hu b) := by
  intro O T hO hT
  refine Precision.Chart.replace_all (T.compContinuousMultilinearMap (L.product η hA hu)) a b ?_
  intro x i
  have hs : Separate (fun v => T (L.product η hA hu v)) :=
    fun y j => Turn.tested_slot L η hA hu hT.tested y j
  exact hs.swap η i (a i) (b i) (fun z =>
    he i _ _ (h.outside hA hO z i) (h.view hA hu hT hO hi z i)) x

end Neutral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
