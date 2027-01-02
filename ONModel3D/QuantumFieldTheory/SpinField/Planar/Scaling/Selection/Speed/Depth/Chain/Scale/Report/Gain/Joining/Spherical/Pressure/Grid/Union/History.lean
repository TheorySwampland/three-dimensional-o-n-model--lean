module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Dynamics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Location

/-! The ordinary gates of the original physical history are the
solution of the patch recurrence, also after quotienting. -/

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

open Precision.Shuffle

def target (m : ℕ) : Operation (Datum M n) where
  relax k := if hk : k < m then (descend_relax h hk).act else 0
  insert k i := if hk : k < m then (op_compatible h d S hk i).act else 0

theorem target_shift (hk : k < m) (x : N W) :
    (target h d S m).relax k (view M n x) = view M n ((O).relax k x) := by
  simp only [target,dite_eq_left hk,Descends.apply]

theorem target_move (hk : k < m) (i : ℕ) (x : N W) :
    (target h d S m).insert k i (view M n x) =
      view M n ((operation h S m).insert k i x) := by
  simp only [target,dite_eq_left hk,Descends.apply]

variable (x : ℕ → N (Surface.State (Cell n) Unit M n)) (m : ℕ)

def history (l k i : ℕ) := gate S (h.history x m l k i)

def merged (l k i : ℕ) := view M n (history h S x m l k i)

variable (hx : ∀ l, Placed (x l))

include d hx in
theorem history_follows (l : ℕ) : follows m (operation h S m) (history h S x m l) := by
  intro k hk i
  have hj (p j : ℕ) : gate S ((h.operation m).insert k p (h.history x m l k j)) =
      (operation h S m).insert k p (gate S (h.history x m l k j)) := by
    rw [operation,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      trim_gate S (Global.Seed.history_placed h d.toRule x hx m l k j)]
    exact causal h d S hk _ _
  simp only [history,Global.Bound.history,Precision.Shuffle.advance,Precision.Shuffle.splitAt,map_add,map_sum,map_smul]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => hj _ _)
  exact congrArg (_ • ·) (Global.gate_lower S _ _ _)

include hx in
theorem merged_follows (l : ℕ) : follows m (target h d S m) (merged h S x m l) := by
  intro k hk i
  simp only [merged,history_follows h d S x m hx l k hk,Precision.Shuffle.advance,Precision.Shuffle.splitAt,
    map_add,map_sum,map_smul,target_shift h d S hk,target_move h d S hk]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
