module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Weave

/-! An idle step reprices both labels at the same total width,
whether it was taken on the first component or on the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union

open Network Network.Flow Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Atlas (Cell)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project Symmetric reprice)
open Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Acceleration.Start.Global (atom)
open Acceleration.Start.Global.Seed (Located)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a b θ : Wide} {r B α : ℝ}

set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "σ" => (1/(n:ℝ))

open Relabel
open Pressure.Convolution (Pulls)
open Global.Seed (Program Placed)

open Spherical.Projection
open Spherical.Projection.Registration (pool_count pool_length pool_extent)
open Real (exp)

variable {c : Wide}

variable {L : Cell n → Global.Kernel (Cell n) Unit M n}
    (h : Global.Bound a θ (Fintype.card (Cell n)) B (Global.menu L))
    (q : Region M n)
    (m : ℕ) {i j : ℕ}

local notation "Λ₀" => h.level m

variable (d : Program a θ B L r (3*M.radius))
local notation "O" => h.operation m

namespace Region

theorem shift_left (hk : i+j < m) (x y : N W) :
    q.weave h m (i+1) j ((operation h q.left m).relax i x) y =
      (target h d (q.left ∪ q.right) m).relax (i+j) (q.weave h m i j x y) := by
  rw [weave_at,weave_at,target_shift h d _ hk]
  refine by_pair
    (f := fun x y => q.pool h m (i+1) j ((O).relax i x) y)
    (g := fun x y => (O).relax (i+j) (q.pool h m i j x y))
    (fun y => (q.pool_left h m _ _ y).comp (pulls_relax h i))
    (fun y => (pulls_relax h _).comp (q.pool_left h m i j y))
    (fun _ => q.pool_right h m _ _ _)
    (fun x => (pulls_relax h _).comp (q.pool_right h m i j x))
    ((Λ₀) i) ((Λ₀) j) ?_ x y
  intro u v
  rw [h.relax_atom (by omega : i < m),pool_atom,pool_atom]
  split
  · rw [h.relax_atom hk,Nat.add_right_comm i 1 j]
  simp only [map_zero]

theorem shift_right (hk : i+j < m) (x y : N W) :
    q.weave h m i (j+1) x ((operation h q.right m).relax j y) =
      (target h d (q.left ∪ q.right) m).relax (i+j) (q.weave h m i j x y) := by
  rw [weave_at,weave_at,target_shift h d _ hk]
  refine by_pair
    (f := fun x y => q.pool h m i (j+1) x ((O).relax j y))
    (g := fun x y => (O).relax (i+j) (q.pool h m i j x y))
    (fun _ => q.pool_left h m _ _ _)
    (fun y => (pulls_relax h _).comp (q.pool_left h m i j y))
    (fun x => (q.pool_right h m _ _ x).comp (pulls_relax h j))
    (fun x => (pulls_relax h _).comp (q.pool_right h m i j x))
    ((Λ₀) i) ((Λ₀) j) ?_ x y
  intro u v
  rw [h.relax_atom (by omega : j < m),pool_atom,pool_atom]
  split
  · rw [h.relax_atom hk,← Nat.add_assoc]
  simp only [map_zero]

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
