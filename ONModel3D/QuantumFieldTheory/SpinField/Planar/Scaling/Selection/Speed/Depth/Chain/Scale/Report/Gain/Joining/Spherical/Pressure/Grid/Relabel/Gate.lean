module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Operation

/-! Projection to a given set of cells respects the registered
permutation classes, both for exact support and for subsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel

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

open Pressure.Convolution (Pulls)
open Global (gate)

theorem view_gate (A : Finset Y) : Descends (M := M) (n := n) (gate A) := by
  refine descends ?_ (⟨0,le_rfl,zero_le_one⟩ : Wide) ?_
  · intro T
    unfold gate
    exact ⟨_,fun _ => rfl⟩
  intro x y hx hy he hi
  have heq := atom_eq (⟨0,le_rfl,zero_le_one⟩ : Wide) hx hy he hi
  by_cases hc : y.1.seen ⊆ A
  · simpa only [atom,map_smul,Global.gate_dirac,he,hc,ite_true] using heq
  simp only [atom,map_smul,Global.gate_dirac,he,ite_eq_right hc,smul_zero]

theorem view_slice (A : Finset Y) : Descends (M := M) (n := n) (Global.slice A) := by
  refine descends ?_ (⟨0,le_rfl,zero_le_one⟩ : Wide) ?_
  · intro T
    unfold Global.slice
    exact ⟨_,fun _ => rfl⟩
  intro x y hx hy he hi
  have heq := atom_eq (⟨0,le_rfl,zero_le_one⟩ : Wide) hx hy he hi
  by_cases hc : y.1.seen = A
  · simpa only [atom,map_smul,Global.slice_atom,he,hc,ite_true] using heq
  simp only [atom,map_smul,Global.slice_atom,he,ite_eq_right hc,smul_zero]

theorem view_lower (hab : a.val ≤ b.val) :
    Descends (M := M) (n := n) (Global.lower a b) := by
  refine descends ?_ b ?_
  · intro T
    unfold Global.lower
    exact ⟨_,fun _ => rfl⟩
  intro x y hx hy he hi
  rw [Global.lower_atom hab,Global.lower_atom hab]
  exact atom_eq _ hx hy he hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
