module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Room

/-! Join two signed inputs using exactly the price of their combined diagram. -/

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
namespace RoomFor
open MeasureTheory
open Slot (price_pos)
variable (h : RoomFor r u v w X Y Z) (η : Wide)

abbrev Pair (F : Frame κ) (u v r : ℝ) (X Y : Finset Site) :=
  Fiber F u r X × Fiber F v r Y

def joined (p : Pair F u v r X Y) : Fiber F w r Z :=
  ⟨_,Support.joined (p.1.property.enlarge h.left h.fst)
    (p.2.property.enlarge h.right h.snd) (h.free p.1 p.2)⟩

def factor (p : Pair F u v r X Y) :=
  Slot.price F η.val (Flow.join p.1.val p.2.val) /
    (Slot.price F η.val p.1.val * Slot.price F η.val p.2.val)

theorem measurable_joined : Measurable (h.joined (F := F)) :=
  (measurable_join.comp ((measurable_subtypeVal.comp measurable_fst).prodMk
    (measurable_subtypeVal.comp measurable_snd))).subtype_mk

theorem measurable_factor : Measurable (factor (F := F) (r := r) (u := u) (v := v)
    (X := X) (Y := Y) η) :=
  ((Slot.measurable_price F η.val).comp (measurable_join.comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd)))).div
      (((Slot.measurable_price F η.val).comp (measurable_subtypeVal.comp measurable_fst)).mul
        ((Slot.measurable_price F η.val).comp (measurable_subtypeVal.comp measurable_snd)))

theorem factor_le (p : Pair F u v r X Y) : |factor η p| ≤ 1 := by
  have hp := mul_pos (price_pos F η.val p.1.val) (price_pos F η.val p.2.val)
  rw [factor,abs_of_pos (div_pos (price_pos _ _ _) hp),div_le_one hp]
  exact Slot.price_join F η.nonneg _ _

def fuse : N (Pair F u v r X Y) →L[ℝ] Space F w r Z :=
  N.push h.joined (factor η) h.measurable_joined (measurable_factor η)
    zero_le_one (factor_le η)

def glue (a : Space F u r X) (b : Space F v r Y) := h.fuse η (N.product a b)

theorem bound (a : Space F u r X) (b : Space F v r Y) :
    ‖h.glue η a b‖ ≤ ‖a‖ * ‖b‖ := by
  have he : ‖h.fuse (F := F) η‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _
  exact ((h.fuse η).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) he).trans (N.norm_product_le a b))

theorem point (a : Fiber F u r X) (b : Fiber F v r Y) :
    h.glue η (Support.point η a) (Support.point η b) = Support.point η (h.joined (a,b)) := by
  simp only [glue,Support.point,map_smul,_root_.smul_apply,N.product_dirac]
  rw [fuse,N.push_dirac,smul_smul,smul_smul,factor]
  refine congrArg (fun c : ℝ => c • N.dirac (h.joined (a,b))) ?_
  have hx := (Slot.price_pos F η.val a.val).ne'
  have hy := (Slot.price_pos F η.val b.val).ne'
  change Slot.price F η.val b.val * Slot.price F η.val a.val *
    (Slot.price F η.val (h.joined (a,b)).val /
      (Slot.price F η.val a.val * Slot.price F η.val b.val)) = _
  rw [mul_comm (Slot.price F η.val b.val),mul_div_cancel₀ _ (mul_ne_zero hx hy)]

theorem tested {T : Space F w r Z →L[ℝ] ℝ} (hT : Tested T) :
    Tested (T.comp (h.fuse η)) := by
  obtain ⟨p,hp⟩ := hT
  exact ⟨N.pull h.joined (factor η) h.measurable_joined (measurable_factor η)
    zero_le_one (factor_le η) p,fun _ => hp _⟩

end RoomFor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
