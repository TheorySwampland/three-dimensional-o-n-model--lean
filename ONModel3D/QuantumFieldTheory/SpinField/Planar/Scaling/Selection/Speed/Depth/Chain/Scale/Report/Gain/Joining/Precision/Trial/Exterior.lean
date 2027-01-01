module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Socket

/-! An exterior family reads a normalized graph at the strong
price. This is a tested functional, invariant under reordering
the nodes of a legal diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)

open Letter.Period.Magnetic.Report (zone Step vacuum)
open Letter.Period.Magnetic.Recovery
open Acceleration.Support (Space)

variable {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Reference.Channel (width m) A}
    (Y : A → Mass F u)
variable (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect) (θ : Wide)
    (e : Fin n ↪ Grid m)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (blank stack_mem)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Acceleration.Support (point single toSingle Fiber)
open Mark.Tree (nodes mem_nodes)
variable {O : Space F ((scale F ℓ).val/2) (scale F ℓ).val {0} →L[ℝ] ℝ}
open Acceleration.Menu (Signal Fits Size picked location)
open Letter.Period.Magnetic.Report (colors colors_apply)
open Letter.Period.Magnetic.Initial (projected)
variable {p : Flow.Pattern} {j i b k : ℕ} (s : Signal A F u Δ σ)
    {γ : ℝ} {h : Slot.Room F u θ γ}
open Letter.Period.Magnetic.Initial.Place (Invariant act Substitute)
open Letter.Period.Magnetic.Initial.Window (shrink)
open Acceleration.Support (toSlot originEquiv slot)
open Letter.Period.Magnetic.Recovery (Exterior)
variable (o : F.Tables) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hv : (scale F ℓ).val/2 < 1/2) {W : Flow.Family}
    (hw : Exterior F ((scale F ℓ).val/2) W)

def against (W : Flow.Family) : Space F (r/2) r {0} →L[ℝ] ℝ :=
  (Slot.pairing hp hv θ W o (F.slice o θ.width)).comp (toSlot r)

theorem against_point (x : Fiber F (r/2) r {0}) :
    against ℓ hp θ o hv W (point θ x) =
      Flow.value F.cost F.period_pos o θ.width (Flow.join W x.val) := by
  have he : toSlot r (point θ x) = Slot.point θ (slot x) :=
    Acceleration.Support.origin_point θ x
  rw [against,ContinuousLinearMap.comp_apply,he,Slot.pairing_point,F.put_slice]
  rfl

theorem act_unit : act Frame.unit = id := by
  funext x
  rw [act,Frame.unit]
  change Letter.Period.Magnetic.Placement.shift 0 (Item.scale ⟨1,one_pos⟩ x) = x
  rw [Flow.scale_one]
  cases x <;> simp [Letter.Period.Magnetic.Placement.shift]

include hw hi in
theorem consistent : Consistent F ℓ θ (against ℓ hp θ o hv W) := by
  refine ⟨⟨N.pre Acceleration.Support.slot Acceleration.Support.measurable_slot
    (Slot.readAt hp hv θ W o (F.slice o θ.width)),fun _ => rfl⟩,?_⟩
  intro x y hxy
  rw [against_point,against_point]
  refine hi Frame.unit _ _ (hw.join hp (slot x)) (hw.join hp (slot y)) ?_
  rw [act_unit,image_id,Mark.Tree.nodes_join,Mark.Tree.nodes_join,hxy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
