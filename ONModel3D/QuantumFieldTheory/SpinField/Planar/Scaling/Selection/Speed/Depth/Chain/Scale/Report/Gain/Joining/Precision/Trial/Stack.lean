module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Clean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Placement

/-! Dilate a collection of subcells without changing the order
of the letters in the resulting family. -/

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
open Letter.Period.Magnetic.Placement (place shift stack)
open QFTInfra.Foundation (Point)
open Critical (Spacing)

theorem place_stack (b : Spacing) (x : Fin n → Flow.Family) :
    place 0 b (stack x) = stack (fun i => place 0 b (x i)) := by
  induction n with
  | zero =>
    apply congrArg (Sigma.mk 0)
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    exact (Flow.Room.place_join 0 b (x 0) (stack (fun i : Fin n => x i.succ))).trans
      (congrArg (Flow.join (place 0 b (x 0))) (ih (fun i => x i.succ)))

theorem shift_scale (c : Point 2) (b : Spacing) (a : Item) :
    Letter.Period.Magnetic.Placement.shift 0 (Item.scale b (Letter.Period.Magnetic.Placement.shift c a)) = Letter.Period.Magnetic.Placement.shift (b.val • c) (Item.scale b a) := by
  cases a <;> simp [Item.scale,Letter.Period.Magnetic.Placement.shift,smul_add]

theorem place_comp (c : Point 2) (a b : Spacing) (x : Flow.Family) :
    place 0 b (place c a x) = place (b.val • c) (b*a) x := by
  refine congrArg (fun f => (⟨x.1,f⟩ : Flow.Family)) ?_
  funext i
  change Letter.Period.Magnetic.Placement.shift 0 (Item.scale b (Letter.Period.Magnetic.Placement.shift c (Item.scale a (x.2 i)))) =
    Letter.Period.Magnetic.Placement.shift (b.val • c) (Item.scale (b*a) (x.2 i))
  rw [shift_scale,Mark.scale_item]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
