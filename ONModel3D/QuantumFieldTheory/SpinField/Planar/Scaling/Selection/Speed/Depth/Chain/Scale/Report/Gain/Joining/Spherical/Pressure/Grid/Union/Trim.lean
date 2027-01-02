module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Region
import Mathlib.Tactic.NormNum

/-! The restriction to a patch keeps exactly the located atoms on
its sublabels. It agrees with the ordinary gate on actual histories. -/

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

variable (M) (S : Finset (Cell n))

def trim : N W →L[ℝ] N W :=
  N.push id (fun x => if Inside S x then (1:ℝ) else 0)
    measurable_id (Measurable.ite (inside_measurable S) measurable_const measurable_const)
    zero_le_one (fun _ => by split <;> norm_num)

theorem pull_trim : Pulls (trim M S) := by
  unfold trim
  apply Convolution.pull_push

variable {M}

theorem trim_atom (u : Wide) (x : W) :
    trim M S (atom u x) = if Inside S x then atom u x else 0 := by
  rw [trim,atom,map_smul,N.push_dirac,id_eq]
  split
  · rw [one_smul]
  rw [zero_smul,smul_zero]

theorem gate_atom (u : Wide) (x : W) :
    gate S (atom u x) = if x.1.seen ⊆ S then atom u x else 0 := by
  rw [atom,map_smul,Global.gate_dirac]
  split
  · rfl
  rw [smul_zero]

theorem view_trim : Descends (trim M S) := by
  let u : Wide := ⟨0,le_rfl,zero_le_one⟩
  refine descends (pull_trim M S) u fun x y hx hy he hi => ?_
  rw [trim_atom,trim_atom]
  by_cases ho : y.1.seen ⊆ S
  · rw [ite_eq_left (show Inside S x from ⟨hx,he.symm ▸ ho⟩),
      ite_eq_left (show Inside S y from ⟨hy,ho⟩)]
    exact Relabel.atom_eq _ hx hy he hi
  rw [ite_eq_right (show ¬Inside S x from fun h => ho (he ▸ h.2)),
    ite_eq_right (show ¬Inside S y from fun h => ho h.2)]

theorem trim_gate {x : N W} (hx : Placed x) : trim M S (gate S x) = gate S x := by
  apply N.ext
  intro T
  rw [trim,N.eval_push,gate,N.eval_push,N.eval_push,← sub_eq_zero,← map_sub]
  refine hx _ fun w hw => ?_
  rw [← Table.eval_apply w,map_sub,Table.eval_apply,Table.eval_apply]
  simp only [N.pull_apply,id_eq,Inside,hw,true_and]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
