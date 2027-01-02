module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Region

/-! Combine the two measurable graph families and the discrete
labels. Off the chosen supports the assembly has zero mass. -/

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

theorem measurable_graph (M : Model F) (n : ℕ) :
    Measurable (fun z : Surface.State (Cell n) Unit M n × Surface.State (Cell n) Unit M n =>
      graph z.1 z.2) := by
  refine Registration.measurable_pool.comp
    (show Measurable (fun z : Surface.State (Cell n) Unit M n × Surface.State (Cell n) Unit M n =>
      Registration.Patch.pair z.1.2.val z.2.2.val) from ?_)
  refine measurable_pi_iff.mpr fun i => ?_
  cases i
  · exact measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)
  exact measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)

theorem measurable_joined (M : Model F) (n : ℕ) :
    Measurable (fun z : Surface.State (Cell n) Unit M n × Surface.State (Cell n) Unit M n =>
      joined z.1 z.2) := by
  let Y₀ := Activation.Label (Cell n) Unit
  have h : Measurable (fun z : Y₀ × Y₀ => (⟨z.1.seen ∪ z.2.seen,fun _ => ()⟩ : Y₀)) :=
    measurable_of_countable _
  exact (h.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).prodMk
    ((M.measurable_pick _ _ _).comp (measurable_graph M n))

namespace Region

variable (q : Region M n) (a b c : Wide)

def weight (z : W × W) :=
  if Inside q.left z.1 ∧ Inside q.right z.2 then min 1 (share a b c z.1 z.2) else 0

theorem weight_measurable : Measurable (q.weight a b c) := by
  refine Measurable.ite
    (((inside_measurable q.left).preimage measurable_fst).inter
      ((inside_measurable q.right).preimage measurable_snd)) ?_ measurable_const
  exact measurable_const.min (((Surface.price_measurable M σ a).comp (measurable_graph M n)).div
    (((Surface.charge_measurable b).comp measurable_fst).mul
      ((Surface.charge_measurable c).comp measurable_snd)))

theorem weight_le (z : W × W) : |q.weight a b c z| ≤ 1 := by
  rw [weight]
  split
  · rw [abs_of_nonneg (le_min zero_le_one (share_pos ..).le)]
    exact min_le_left ..
  rw [abs_zero]
  exact zero_le_one

def assemble : N (W × W) →L[ℝ] N W :=
  N.push _ (q.weight a b c) (measurable_joined M n) (q.weight_measurable a b c)
    zero_le_one (q.weight_le a b c)

theorem pull_assemble : Pulls (q.assemble a b c) := by
  unfold assemble
  apply Convolution.pull_push

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
