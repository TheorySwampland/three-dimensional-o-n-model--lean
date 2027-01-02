module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Trim

/-! Restrict the measured dynamics to a single patch while keeping
the full width schedule. No derivative from a neighbouring patch is used. -/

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

open Global (gate)

variable {L : Cell n → Global.Kernel (Cell n) Unit M n}
    (h : Global.Bound a θ (Fintype.card (Cell n)) B (Global.menu L))
    {A : ℝ} (d : Program a θ B L r A)
    (S : Finset (Cell n)) {m k : ℕ}

local notation "O" => h.operation m

def operation (m : ℕ) : Operation (N W) where
  relax := (h.operation m).relax
  insert k i := (gate S).comp (((h.operation m).insert k i).comp (trim M S))

theorem pull_gate : Pulls (Global.gate (Z := Unit) (M := M) (m := n) S) := by
  unfold gate
  apply Convolution.pull_push

theorem pull_insert (hk : k < m) (i : ℕ) :
    Pulls ((operation h S m).insert k i) :=
  (pull_gate S).comp ((pulls_insert h hk i).comp (pull_trim M S))

include d

theorem chosen (hk : k < m) (i : ℕ) (x : W) :
    (operation h S m).insert k i (atom (h.level m k) x) =
      if Inside S x then ∑ p ∈ S, row L p (h.level m (k+1)) i x else 0 := by
  rw [operation,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,trim_atom]
  split
  next hx =>
    rw [h.insert_atom hk,map_smul,Global.menu_gate L S d.visited,ite_eq_left hx.2,Finset.smul_sum]
    rfl
  rw [map_zero,map_zero]

theorem causal (hk : k < m) (i : ℕ) (v : N W) :
    gate S ((O).insert k i v) = gate S ((O).insert k i (gate S v)) := by
  have hp := (pull_gate (M := M) S).comp (pulls_insert h hk i)
  apply N.ext
  intro T
  refine congrFun (Global.Bound.tested_atom (a := h.level m k)
    (hp T) ((hp.comp (pull_gate S)) T) ?_) v
  intro w
  dsimp only
  rw [gate_atom]
  split
  · rfl
  next hw =>
    rw [h.insert_atom hk,map_smul,d.toRule.outside S _ _ _ hw,smul_zero]
    simp only [map_zero]

theorem op_compatible (hk : k < m) (i : ℕ) :
    Descends ((operation h S m).insert k i) :=
  (view_gate S).comp ((descend_insert h d hk i).comp (view_trim S))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
