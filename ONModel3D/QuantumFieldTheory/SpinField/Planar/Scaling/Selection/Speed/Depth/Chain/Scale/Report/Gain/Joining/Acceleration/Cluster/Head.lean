module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Children

/-! At first order, a single occupied site contributes
its isolated transport to the parent singleton and nothing
to any higher support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

open Register (fiber mem_fiber constant)
local notation "Input" => ℝ × Pair F u r

open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Register (fine)
open Lag (Cut Collar)
variable {γ : ℝ} {y x : Site} {w : Collar F u r (r*δ/10) a}

theorem head_large (q : ℝ) (Y : Bundle.SupportIndex) : layer g η q Y.val 1 1 = 0 := by
  refine sum_eq_zero fun D hD => ?_
  rw [contribution]
  refine dite_eq_right fun he => ?_
  obtain ⟨x,rfl⟩ := singleton_size he.2.2 (mem_fiber.mp hD).2.2
  have hu := he.2.1
  rw [Register.output,singleton_biUnion,Register.title_singleton] at hu
  have hv := Y.property
  rw [← hu,card_singleton] at hv
  omega

theorem head_small (hr : Slot.Room F u η γ) (w : Collar F u r (r*δ/10) a)
    (q : ℝ) (z : Input) (y : Site) :
    Bundle.home y (layer g η q {y} 1 1 (fun _ => z)) =
      ∑ i : Grid m, w.move hr i (z.2.2 (width m • y + i.val)) := by
  rw [layer,Register.anchor_singleton,children g,sum_image (child_injective m y).injOn,
    _root_.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hh : Matches m H {y} 1 (child y i) :=
    ⟨(mem_fiber.mp (child_mem g y i)).1,child_output y i,card_singleton _⟩
  rw [contribution,dite_eq_left hh]
  exact term_child g η hr w i q z rfl hh.1.1 hh.2.1


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
