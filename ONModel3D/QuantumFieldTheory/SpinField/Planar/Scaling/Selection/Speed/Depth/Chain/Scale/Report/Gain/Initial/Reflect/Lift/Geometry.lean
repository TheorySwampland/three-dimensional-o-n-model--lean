module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Mirror.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Ball
import Mathlib.Tactic.NormNum

/-! Daughter regions, exterior support and the twenty-seven possible parent cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Lift

open MeasureTheory Finset Reference Carrier Readout
open Critical Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width tile tile_disjoint)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Sensor)
open Carrier.Spin (cellValue)

local notation "moveBox" => StatisticalMechanics.move

variable {M t r s ℓ : ℕ} {V W : Finset Site} {z : Site}

theorem region_move (M r : ℕ) (z : Site) :
    region M (moveBox z (box r)) = moveBox (width M • z) (box (combine r M)) := by
  rw [region,← Block.ball_eq,Block.ball,Block.center,zero_add]
  rfl

theorem region_box (M r : ℕ) : region M (box r) = box (combine r M) := by
  simpa only [Wall.zero_box,smul_zero] using region_move M r 0

theorem region_disjoint (M : ℕ) (h : Disjoint V W) : Disjoint (region M V) (region M W) := by
  refine Finset.disjoint_left.mpr fun _ hx hy => ?_
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  exact Finset.disjoint_left.mp h hi ((Block.tile_unique hx hy).symm ▸ hj)

theorem region_mono (M : ℕ) (h : V ⊆ W) : region M V ⊆ region M W := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,h hi,hx⟩

/-- All cells which could meet the ball with radius one block
width around the target belong to this set. -/
def nearby (M : ℕ) (z : Site) : Finset Site :=
  moveBox (Block.index 0 M z) (box 1)

theorem nearby_card (M : ℕ) (z : Site) : (nearby M z).card = 27 := by
  rw [nearby,StatisticalMechanics.move,card_map,StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  norm_num

theorem affected (h : t ≤ width M ∨ Disjoint (region M V) (moveBox z (box t))) :
    ∀ i ∈ V, i ∉ nearby M z → Disjoint (tile 0 M i) (moveBox z (box t)) := by
  intro i hi hn
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  rcases h with ht|hd
  · apply hn
    rw [nearby,Block.mem_move_box,Nat.cast_one]
    exact Block.tile_near hx (Block.index_mem 0 M z)
      (((Block.mem_move_box ..).mp hx').trans (Nat.cast_le.mpr ht))
  exact Finset.disjoint_left.mp hd (mem_biUnion.mpr ⟨i,hi,hx⟩) hx'

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {f : (Site → A) → ℝ}

theorem outside (hf : Reads V f) (hd : Disjoint V (moveBox z (box r)))
    (P : Sensor A 0 ℓ) (ht : t ≤ combine r ℓ) :
    Wall.Outside (width ℓ • z) t (cellValue P f) := by
  have h := region_disjoint ℓ hd
  rw [region_move] at h
  exact hf.outside P fun i hi => h.mono
    (fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩)
    (Finset.map_subset_map.mpr (Cut.box_subset ht))

theorem outer (hf : Reads V f) (hd : Disjoint V (box r))
    (P : Sensor A 0 ℓ) (ht : t ≤ combine r ℓ) : Wall.Outside 0 t (cellValue P f) := by
  have h : Disjoint V (moveBox 0 (box r)) := by rwa [Wall.zero_box]
  simpa only [smul_zero] using outside hf h P ht

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
