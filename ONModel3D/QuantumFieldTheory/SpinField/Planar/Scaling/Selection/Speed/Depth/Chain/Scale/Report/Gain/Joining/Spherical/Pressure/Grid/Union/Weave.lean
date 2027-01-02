module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.History

/-! Price the two-slot map at the total insertion index, leaving
each input at the width of its own history. -/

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

theorem antitone {i j : ℕ} (hij : i ≤ j) : ((Λ₀) j).val ≤ ((Λ₀) i).val :=
  max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
    (div_nonneg (sub_nonneg.mpr h.room.le) (Nat.cast_nonneg _))) _)

namespace Region

def pool (i j : ℕ) := q.product ((Λ₀) (i+j)) ((Λ₀) i) ((Λ₀) j)

theorem pool_atom (i j : ℕ) (x y : W) :
    q.pool h m i j (atom ((Λ₀) i) x) (atom ((Λ₀) j) y) =
      if Inside q.left x ∧ Inside q.right y then atom ((Λ₀) (i+j)) (joined x y) else 0 :=
  q.product_atom (antitone h m (Nat.le_add_right ..)) (antitone h m (Nat.le_add_left ..)) x y

theorem pool_left (i j : ℕ) (y : N W) : Pulls fun x => q.pool h m i j x y :=
  q.pull_left _ _ _ _

theorem pool_right (i j : ℕ) (x : N W) : Pulls (q.pool h m i j x) :=
  q.pull_right _ _ _ _

def weave (i j : ℕ) : N W →ₗ[ℝ] N W →ₗ[ℝ] Datum M n :=
  LinearMap.mk₂ ℝ (fun x y => view M n (q.pool h m i j x y))
    (fun x y z => by rw [map_add,LinearMap.add_apply,map_add])
    (fun t x y => by rw [map_smul,LinearMap.smul_apply,map_smul])
    (fun x y z => by rw [map_add,map_add])
    (fun t x y => by rw [map_smul,map_smul])

theorem weave_at (i j : ℕ) (x y : N W) :
    q.weave h m i j x y = view M n (q.pool h m i j x y) := rfl

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
