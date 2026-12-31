module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All cell centers, raw spin positions and parent tiles use one
fixed chart at the observed level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

def loc (m ℓ N : ℕ) := axis (tick m ℓ N)

def centerAt (m ℓ N a : ℕ) (x : Site) := axis (size m ℓ N a) x

theorem centerAt_eq (m ℓ N a : ℕ) (x : Site) :
    loc m ℓ N (Block.center 0 (Layout.radius m ℓ a) x) = centerAt m ℓ N a x := by
  rw [loc,Block.center,zero_add,axis_mul]
  rfl

theorem center_mem (a : ℕ) (x : Site) : Block.center 0 a x ∈ tile 0 a x :=
  mem_move_box.mpr (by rw [dist_self]; positivity)

theorem center_near (h : x ∈ tile 0 (Layout.radius m ℓ a) y) :
    dist (loc m ℓ N x) (centerAt m ℓ N a y) < size m ℓ N a/2 := by
  rw [← centerAt_eq,loc,axis_dist (tick_pos ..)]
  refine (mul_le_mul_of_nonneg_left (mem_move_box.mp h) (tick_pos ..).le).trans_lt ?_
  rw [size,stride,width]
  push_cast
  linarith only [tick_pos m ℓ N]

theorem locate (x : Site) (a : ℕ) :
    dist (loc m ℓ N x)
      (centerAt m ℓ N a (index 0 (Layout.radius m ℓ a) x)) < size m ℓ N a/2 :=
  center_near (index_mem ..)

theorem position_mem (L : Layout m) (ℓ : ℕ) (i : L.Index) : L.position ℓ i ∈ L.pixels ℓ i :=
  center_mem _ _

theorem pixel_near (h : x ∈ L.pixels ℓ i) :
    dist (point L ℓ N i) (loc m ℓ N x) < size m ℓ N (L.level i)/2 := by
  rw [dist_comm]
  exact center_near h

theorem unique_pixel (h : L.level i = L.level j) (hi : x ∈ L.pixels ℓ i)
    (hj : x ∈ L.pixels ℓ j) : i = j := by
  rw [Layout.pixels,h] at hi
  exact L.slot_unique h ((mem_tile.mp hi).symm.trans (mem_tile.mp hj))

def Regular (L : Layout m) := ∀ a z, L.Regular a z

theorem below_pixels (h : Regular L) (hb : Below L i j) (ℓ : ℕ) :
    L.pixels ℓ j ⊆ L.pixels ℓ i := by
  have hh : Descends L i j := (mem_filter.mp (mem_below.mpr hb)).2
  clear hb
  induction hh with
  | first => exact Subset.rfl
  | @step z d _ ih => exact (L.daughter_pixels ℓ z (h _ _) d).trans ih

theorem below_near (h : Regular L) (hb : Below L i j) :
    dist (point L ℓ N i) (point L ℓ N j) < size m ℓ N (L.level i)/2 := by
  have h₀ := pixel_near (N := N) (below_pixels h hb ℓ (position_mem L ℓ j))
  rw [loc,point_eq] at h₀
  exact h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
