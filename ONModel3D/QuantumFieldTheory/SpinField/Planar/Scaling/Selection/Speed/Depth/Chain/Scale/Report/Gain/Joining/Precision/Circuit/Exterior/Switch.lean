module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Mixed

/-! Use one calibrated slot with arbitrary masses in all other supports of a registered product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Function (update update_of_ne update_self)
open QFTInfra.Foundation (Point)
variable {n : ℕ} {P : Fin n → Finset Site}
    (L : Layout F u v r s P Y) (x : ∀ i, Fiber F u r (P i)) (i : Fin n)

theorem product_separate (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {T : Space F v s Y →L[ℝ] ℝ} (ht : Tested T) (η : Wide) :
    Separate (fun y => T (L.product η hA hu y)) :=
  fun y j => Turn.tested_slot L η hA hu ht y j

variable (h : Room F u η γ) {T : Space F v s Y →L[ℝ] ℝ}
    (ht : Reading η o O T) (hO : Separation F v s Y O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

include ht hO hi in
theorem switch (ho : Open L i) (he : P i = {0}) (a b : Mass F u)
    (hp : ∀ W : Family, Mark.Book.Remote F W → probe h o W a = probe h o W b)
    (y : ∀ j, Space F u r (P j)) :
    T (L.product η h.fit.one h.upper (update y i (input r he a))) =
      T (L.product η h.fit.one h.upper (update y i (input r he b))) := by
  have hf := product_separate L h.fit.one h.upper ht.tested η
  refine hf.swap η i _ _ (fun x => ?_) y
  exact (one L x i h ht hO hi ho he a).trans
    ((hp _ (socket_remote L x i h.fit.one hO ho)).trans
      (one L x i h ht hO hi ho he b).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
