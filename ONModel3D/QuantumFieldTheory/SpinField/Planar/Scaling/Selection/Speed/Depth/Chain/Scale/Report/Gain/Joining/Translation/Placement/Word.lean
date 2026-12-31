module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Decoder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Iteration

/-! Reading a word in one transported chart is the exact uncorrected bottom iteration of its compact-test evaluations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D step)
open Stress
variable {m : ℕ} {H : Word A m → Law A} {p : Decoder Index A} {Δ : ℝ}

open Recovery.Layer.Band.Tree (child child_mem offset push)
open Stress.Fixed.Construction.Mesh.Root

def tree (Δ : ℝ) (m : ℕ) (x : Index → ℝ) : ℕ → Site → Index → ℝ
  | 0, _ => x
  | j+1, z => descend Δ m (offset m z) (tree Δ m x j (Block.index 0 m z))

theorem tree_child (Δ : ℝ) (m : ℕ) (x : Index → ℝ) (k : ℕ) (z : Site) (d : ↥(box m)) :
    tree Δ m x (k+1) (child m z d) = descend Δ m d (tree Δ m x k z) := by
  have he := Block.mem_tile.mp (child_mem m z d)
  have ho : offset m (child m z d) = d := by
    apply Subtype.ext
    change child m z d - width m • Block.index 0 m (child m z d) = d.val
    rw [he,child,add_sub_cancel_left]
  rw [tree,he,ho]

def bottom (Δ : ℝ) (m : ℕ) (p : Decoder Index A) (x : Index → ℝ) (k : ℕ) (z : Site) :=
  p.law (tree Δ m x k z)

theorem pushed (Δ : ℝ) (H : Word A m → Law A) (p : Decoder Index A) (x : Index → ℝ)
    (k j : ℕ) (z : Site) :
    (push (fun _ => H))^[k] (bottom Δ m p x (j+k)) z =
      ((channel Δ H)^[k] p).law (tree Δ m x j z) := by
  induction k generalizing j z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',show j+(k+1) = j+1+k by omega,push,
      Function.iterate_succ_apply' (channel Δ H)]
    refine congrArg (fun l : Law (Word A m) => l.bind H) (congrArg Law.array ?_)
    exact funext fun d => by rw [ih,tree_child]

theorem word (Δ : ℝ) (H : Word A m → Law A) (p : Decoder Index A) (x : Index → ℝ)
    (k : ℕ) (z : Site) :
    (Law.array fun d : ↥(box m) =>
      (push (fun _ => H))^[k] (bottom Δ m p x (k+1)) (child m z d)) =
        (bundle Δ m ((channel Δ H)^[k] p)).law x := by
  refine congrArg Law.array (funext fun d => ?_)
  rw [Nat.add_comm k 1,pushed,tree_child]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
