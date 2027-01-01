module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Undo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Update

/-! The original exterior reading, tested on the dilated graph,
is exactly its reading in the affine frame of the child. -/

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
open Letter.Period.Magnetic.Placement (place)
open Letter.Period.Magnetic.Initial.Place (restore)


include hw hi

theorem back_point (x : Slot.Local F u) :
    against ℓ hp θ o hv W (Precision.Seed.Shrink.push ℓ hu hp θ (Slot.point θ x)) =
      Slot.pairing hp hu θ (back F ℓ W) o (F.slice o θ.width) (Slot.point θ x) := by
  rw [Precision.Seed.Shrink.push_point,against_point,Slot.pairing_point,F.put_slice]
  symm
  refine hi (0,scale F ℓ) _ _ ((back_exterior ℓ hu hw).join hp x)
    (hw.join hp (slot (Precision.Seed.Shrink.graph ℓ hu x))) ?_
  rw [Mark.Tree.nodes_join,image_union,back,restore,Mark.Tree.nodes_join]
  exact congrArg (nodes W ∪ ·) (Letter.Period.Magnetic.Initial.Place.nodes (0,scale F ℓ) x.val).symm

theorem back_test (M : Mass F u) :
    against ℓ hp θ o hv W (Precision.Seed.Shrink.push ℓ hu hp θ M) =
      Slot.pairing hp hu θ (back F ℓ W) o (F.slice o θ.width) M := by
  have ha := pushed_test ℓ hu hp θ (consistent ℓ hp θ o hi hv hw).tested
  have hb : Tested (Slot.pairing hp hu θ (back F ℓ W) o (F.slice o θ.width)) :=
    ⟨_,fun _ => rfl⟩
  exact congrFun (ha.ext_point θ hb (back_point ℓ hu hp θ o hi hv hw)) M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
