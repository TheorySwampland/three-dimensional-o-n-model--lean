module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rooms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Catalogue
public import ONModel3D.StatisticalMechanics.Cylinder

/-! Use the complete descendants of the chosen top cube as finite trial regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Filter StatisticalMechanics
open Acceleration Turn
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Experiment (reach reach_enlarges)
open scoped Classical

variable {m N i k : ℕ} {H : ℝ} {X Y U V : Finset Site}

def boxes (m N k i : ℕ) := box (Experiment.reach m (N-i) k)

theorem child_mem_iff (hi : i < N) (x : Site) :
    x ∈ boxes m N k i ↔ Block.index 0 m x ∈ boxes m N k (i+1) := by
  rw [boxes,boxes,show N-i = N-(i+1)+1 by omega,Experiment.Layout.reach_succ]
  exact Recovery.Layer.Band.Tree.index_iff.symm

theorem boxes_top (m N k : ℕ) : boxes m N k N = box k := by
  rw [boxes,Nat.sub_self,Experiment.reach]

variable {ι : Type} {f : Filter ι} {n K : ι → ℕ}

theorem boxes_grow (m : ℕ) (n : ι → ℕ) (hk : Tendsto K f atTop) (i : ℕ) :
    Tendsto (fun j => boxes m (n j) (K j) i) f atTop := by
  have he : Tendsto (fun j => Experiment.reach m (n j-i) (K j)) f atTop :=
    tendsto_atTop_mono (fun _ => reach_enlarges ..) hk
  exact tendsto_atTop.mpr fun Y => he.eventually (eventually_subset_box Y)

theorem boxes_inside (hi : i < N) :
    (boxes m N k i).image (Block.index 0 m) ⊆ boxes m N k (i+1) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact (child_mem_iff hi x).mp hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
