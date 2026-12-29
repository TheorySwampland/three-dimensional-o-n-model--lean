module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Geometry
import Mathlib.Tactic.Ring

/-! Fix the integer prediction radius for a coarse distance.
The fourfold walls fit in the parent box and are separated at
the distances used by the cutoff estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Equator.Window.Prediction (gap gap_le gap_symm gap_triangle move_inside)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match (center_gap)
open Selection.Observation.Estimate.Single (origin)
open Stress.Fixed.Construction.Mesh.Root.Block (center width)

def wallRadius (l n : ℕ) : ℕ := ((n+1)/100)*l

theorem wallRadius_large {l n : ℕ} (hl : 1 ≤ l) (hn : 199 ≤ n) :
    l+1 ≤ wallRadius l n := by
  have hh : 2 ≤ (n+1)/100 := by omega
  exact (show l+1 ≤ 2*l by omega).trans (Nat.mul_le_mul_right l hh)

theorem within_width {m : ℕ} {j k : Site} (hj : j ∈ box m) (hk : k ∈ box m) :
    gap j k < width m := by
  have h₁ : gap 0 j ≤ m := gap_le.mpr (by simpa only [origin] using hj)
  have h₂ : gap 0 k ≤ m := gap_le.mpr (by simpa only [origin] using hk)
  have hd := gap_triangle j 0 k
  rw [gap_symm j 0] at hd
  unfold width
  omega

theorem inside_parent {l m n : ℕ} {i : Site} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hi : i ∈ box m) (hn : n < width m) :
    StatisticalMechanics.move (center 0 l i) (box (4*wallRadius l n)) ⊆ box (4*combine m l) := by
  have h₀ : gap 0 i ≤ m := gap_le.mpr (by simpa only [origin] using hi)
  have hg : gap 0 (center 0 l i) ≤ m*width l := by
    have hc := center_gap 0 l 0 i
    rw [show center 0 l 0 = 0 by simp [center]] at hc
    rw [hc,mul_comm m]
    exact Nat.mul_le_mul_left _ h₀
  have hq : (n+1)/100 ≤ m := by unfold width at hn; omega
  have hr : wallRadius l n ≤ m*l := Nat.mul_le_mul_right l hq
  have hw : 2*l ≤ width l := by unfold width; omega
  have hR : 4*wallRadius l n ≤ 2*(m*width l) := by
    calc
      _ ≤ 4*(m*l) := Nat.mul_le_mul_left _ hr
      _ = 2*(m*(2*l)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)
  rw [← origin (box (4*combine m l))]
  apply move_inside
  unfold combine
  omega

theorem shell_apart {l m n : ℕ} {i j k : Site} (hl : 1 ≤ l) (hn : 199 ≤ n)
    (hj : j ∈ shell m i n) (hk : k ∈ shell m i n) :
    4*wallRadius l n + 4*wallRadius l (gap j k) < gap (center 0 l i) (center 0 l j) := by
  have hj' := (Finset.mem_filter.mp hj).2
  have hk' := (Finset.mem_filter.mp hk).2
  have ht := gap_triangle j i k
  rw [gap_symm j i] at ht
  have hd : gap j k ≤ 4*(n+1) := by omega
  have hbound : 4*((n+1)/100)+4*((gap j k+1)/100) ≤ gap i j := by omega
  have hw : l < width l := by unfold width; omega
  rw [center_gap]
  calc
    _ = (4*((n+1)/100)+4*((gap j k+1)/100))*l := by unfold wallRadius; ring
    _ ≤ gap i j*l := Nat.mul_le_mul_right _ hbound
    _ < _ := by rw [mul_comm (gap i j) l]; exact Nat.mul_lt_mul_of_pos_right hw (by omega)

theorem pair_apart {l : ℕ} {j k : Site} (hl : 1 ≤ l) (hd : 199 ≤ gap j k) :
    4*wallRadius l (gap j k) + 4*wallRadius l (gap j k) < gap (center 0 l j) (center 0 l k) := by
  have hbound : 8*((gap j k+1)/100) ≤ gap j k := by omega
  have hw : l < width l := by unfold width; omega
  rw [center_gap]
  calc
    _ = (8*((gap j k+1)/100))*l := by unfold wallRadius; ring
    _ ≤ gap j k*l := Nat.mul_le_mul_right _ hbound
    _ < _ := by rw [mul_comm (gap j k) l]; exact Nat.mul_lt_mul_of_pos_right hw (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
