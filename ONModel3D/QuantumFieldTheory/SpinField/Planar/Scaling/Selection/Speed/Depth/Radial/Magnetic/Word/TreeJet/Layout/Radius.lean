module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Core
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stop one full layer below the aperture, then choose the number of
cells from the actual width of that layer. -/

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

def depth (m j d : ℕ) := stop m 32 (thickness 4 j) d

def cell (m j d : ℕ) := extent m (depth m j d)

def reach (m j d : ℕ) := (3*d)/(8*width (cell m j d))

def origin (m j d : ℕ) (p : Site) := ancestor m (depth m j d + 1) p

def hub (m j d : ℕ) (p : Site) := center 0 (cell m j d) (origin m j d p)

def report (m j d : ℕ) (p : Site) : ℕ × Finset Site :=
  (depth m j d, ring (origin m j d p) (reach m j d))

structure Room (m j d : ℕ) : Prop where
  base : 1 < width m
  fits : width m * (32*thickness 4 j) ≤ d

namespace Room

theorem positive (j : ℕ) : 0 < thickness 4 j :=
  Nat.pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))

variable (h : Room m j d)
include h

theorem bounds : width (cell m j d) * (32*thickness 4 j) ≤ d ∧
    d < width (cell m j d) * width m * (32*thickness 4 j) := by
  obtain ⟨ha,hb⟩ := Survey.dimensions h.base (by decide : 0 < 32) (positive j) h.fits
  rw [pow_succ] at hb
  rw [← width_extent] at ha hb
  exact ⟨ha,hb⟩

theorem width_le : 32 * width (cell m j d) ≤ d := by
  refine le_trans ?_ h.bounds.1
  rw [mul_comm 32]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (positive j))

theorem size : 12*thickness 4 j ≤ reach m j d ∧
    reach m j d < 12*width m*thickness 4 j := by
  let w := width (cell m j d)
  have hw := Nat.mul_pos (by decide : 0 < 8) (Block.width_pos (cell m j d))
  constructor
  · apply (Nat.le_div_iff_mul_le hw).mpr
    calc
      _ = 3 * (w * (32*thickness 4 j)) := by dsimp [w]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h.bounds.1
  · apply (Nat.div_lt_iff_lt_mul hw).mpr
    exact (Nat.mul_lt_mul_of_pos_left h.bounds.2 (by decide : 0 < 3)).trans_eq (by ring)

theorem gap : thickness 4 j ≤ reach m j d - reach m j d / 2 := by
  have := h.size.1
  omega

omit h in
theorem scale :
    8 * (reach m j d * width (cell m j d)) ≤ 3*d ∧
    3*d < 8 * ((reach m j d + 1) * width (cell m j d)) := by
  have hw := Nat.mul_pos (by decide : 0 < 8) (Block.width_pos (cell m j d))
  constructor
  · rw [mul_left_comm]
    exact Nat.div_mul_le_self _ _
  rw [mul_left_comm 8]
  exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)

theorem radii :
    d ≤ 8 * (reach m j d / 2 * width (cell m j d)) ∧
    2 * (combine (reach m j d) (cell m j d) + cell m j d) ≤ d ∧
    d < 4 * (reach m j d * width (cell m j d)) := by
  obtain ⟨ha,hb⟩ := scale (m := m) (j := j) (d := d)
  rw [Nat.add_mul,one_mul] at hb
  have hc := h.width_le
  have he := Nat.mul_le_mul_right (width (cell m j d))
    (show reach m j d ≤ 2*(reach m j d/2)+1 by omega)
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at he
  have hf : 2*cell m j d ≤ width (cell m j d) := by unfold width; omega
  unfold combine
  omega

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
