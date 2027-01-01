module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lift the two districts to the original lattice after centering on a
physical wall. The inner chart includes an entire block around each
of its input letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (combine_assoc)
open Stress.Fixed.Construction (cubeWall)

variable {r : ℕ} {y : Site}

def bias (m j d L : ℕ) (p y : Site) := center 0 L (hub m j d p) - y

theorem lifted {n : ℕ} :
    x-y ∈ region (bias m j d L p y) (combine (cell m j d) L) (box n) ↔
    x ∈ region 0 L (StatisticalMechanics.move (hub m j d p) (box (combine n (cell m j d)))) := by
  rw [Block.region_box,Block.mem_move_box,bias,sub_sub_sub_cancel_right,
    Block.mem_region,← Block.mem_ball,Block.ball,Block.mem_move_box]
  change ‖x - center 0 L (hub m j d p)‖ ≤ (combine n (combine (cell m j d) L) : ℝ) ↔
    _ ≤ (combine (combine n (cell m j d)) L : ℝ)
  rw [combine_assoc]

structure Aligned (L d r : ℕ) (p y : Site) : Prop where
  center_le : dist (center 0 L p) y ≤ 10*(width L : ℝ)
  wall : 3*(width L*d) ≤ 4*r

namespace Room

variable (h : Room m j d)
include h

theorem minimum : 64 ≤ d := by
  have hp := positive j
  have hb := h.base
  exact (Nat.mul_le_mul (show 2 ≤ width m by omega)
    (show 32 ≤ 32*thickness 4 j by omega)).trans h.fits

theorem raw (hs : Aligned L d r p y) (hx : x ∈ region 0 L (outer m j d p)) :
    ‖x-y‖ + 1 ≤ r := by
  let z := Block.index 0 L x
  have h₁ := Block.tile_dist (Block.index_mem 0 L x)
  have h₂ : dist (center 0 L z) (center 0 L p) ≤ (width L : ℝ) * ((d:ℝ)/2) := by
    rw [Block.center_dist]
    exact mul_le_mul_of_nonneg_left (h.limit (Block.mem_region.mp hx)) (Nat.cast_nonneg _)
  have h₃ : (3:ℝ)*(width L*d : ℝ) ≤ 4*r := by exact_mod_cast hs.wall
  have h₄ := mul_le_mul_of_nonneg_left
    (show (64:ℝ) ≤ d by exact_mod_cast h.minimum) (Nat.cast_nonneg (α := ℝ) (width L))
  have h₅ : (width L : ℝ) = 2 * L + 1 := by simp [width]
  rw [← dist_eq_norm]
  linarith only [h₁,h₂,h₃,h₄,h₅,hs.center_le,Nat.cast_nonneg (α := ℝ) L,
    dist_triangle x (center 0 L z) (center 0 L p),dist_triangle x (center 0 L p) y]

theorem support (hs : Aligned L d r p y) :
    region (bias m j d L p y) (combine (cell m j d) L) (box (reach m j d)) ⊆ box (r-1) := by
  intro x hx
  have h₁ : x+y ∈ region 0 L (outer m j d p) :=
    lifted (y := y) |>.mp (by rwa [add_sub_cancel_right])
  have h₂ := h.raw hs h₁
  rw [add_sub_cancel_right] at h₂
  have hr : 1 ≤ r := Nat.one_le_cast.mp (le_trans (le_add_of_nonneg_left (norm_nonneg x)) h₂)
  rw [mem_box_norm,Nat.cast_sub hr,Nat.cast_one]
  exact le_sub_iff_add_le.mpr h₂

theorem disjoint (hs : Aligned L d r p y) :
    Disjoint (cubeWall r)
      (region (bias m j d L p y) (combine (cell m j d) L) (domain (reach m j d))) := by
  refine disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 (h.support hs ?_)
  exact Block.mem_region.mpr (Critical.Cut.box_subset (Nat.sub_le _ _) (Block.mem_region.mp hy))

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
