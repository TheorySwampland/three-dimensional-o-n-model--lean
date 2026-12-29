module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Volume

/-! The local wall can be updated inside the strict parent interior
while leaving all sufficiently distant coarse readings untouched. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Equator.Window.Prediction (gap move_inside)
open Recovery.Layer.Band.Tree (combine index_iff)
open Recovery.Layer.Match (center_gap)
open Selection.Observation.Estimate.Single (origin)
open Stress.Fixed.Construction.Mesh.Root.Block (center width tile mem_tile)

theorem room {l m n : ℕ} {i : Site} (hl : 1 ≤ l)
    (h : gap 0 i + (n+1)/100 ≤ m) :
    StatisticalMechanics.move (center 0 l i) (box (wallRadius l n)) ⊆ box (combine m l - 1) := by
  have hw : l ≤ width l := by unfold width; omega
  have hc := center_gap 0 l 0 i
  rw [show center 0 l 0 = 0 by simp [center]] at hc
  have hrad : wallRadius l n ≤ width l*((n+1)/100) := by
    rw [wallRadius,mul_comm (width l)]
    exact Nat.mul_le_mul_left _ hw
  rw [← origin (box (combine m l - 1))]
  apply move_inside
  calc
    _ ≤ width l*(gap 0 i + (n+1)/100) := by
      rw [hc,Nat.mul_add]
      exact Nat.add_le_add_left hrad _
    _ ≤ width l*m := Nat.mul_le_mul_left _ h
    _ ≤ _ := by unfold combine; rw [mul_comm m]; omega

theorem avoid {l n : ℕ} {i j : Site} (hl : 1 ≤ l) (h : n < gap i j) :
    Disjoint (StatisticalMechanics.move (center 0 l i) (box (wallRadius l n)))
      (StatisticalMechanics.move (center 0 l j) (box l)) := by
  have hq : (n+1)/100+1 ≤ gap i j := by omega
  have hw : l < width l := by unfold width; omega
  apply apart
  rw [center_gap]
  calc
    _ = ((n+1)/100+1)*l := by rw [wallRadius,Nat.add_mul,Nat.one_mul]
    _ ≤ gap i j*l := Nat.mul_le_mul_right _ hq
    _ < _ := by rw [mul_comm (gap i j) l]; exact Nat.mul_lt_mul_of_pos_right hw (by omega)

theorem cell_inside {l m : ℕ} {i : Site} (hi : i ∈ box m) :
    StatisticalMechanics.move (center 0 l i) (box l) ⊆ box (combine m l) := by
  intro x hx
  apply index_iff.mp
  have hx' : x ∈ tile 0 l i := hx
  rw [mem_tile.mp hx']
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
