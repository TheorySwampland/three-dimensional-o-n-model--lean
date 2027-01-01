module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Bound
import Mathlib.Tactic.Linarith

/-! A fixed fraction of the nominal diameter stays in the hidden region of the thick report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Reference Recovery.Letter
open Block (width center region)
open Layout (Room diameter)
open scoped Classical

variable {m N L j d r : ℕ} {p x : Site} {a : Signal.Mark} {ρ q : Spacing}

def height (L d : ℕ) := d / 16 * width L

theorem size (h : Layout.Placed m N j d p) : 320 ≤ d := by
  have hj := (Nat.le_mul_of_pos_right 25 (Block.width_pos m)).trans h.large
  have hh : 25 ≤ Survey.thickness 4 (j^N) :=
    hj.trans ((Nat.le_self_pow (by have := h.exponent; omega : N ≠ 0) j).trans
      ((le_max_right 1 _).trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _)))
  have hs := (Nat.le_mul_of_pos_left _ (Block.width_pos m)).trans h.room.fits
  omega

theorem wide (hd : 320 ≤ d) (L : ℕ) : 20 * width L ≤ height L d :=
  Nat.mul_le_mul_right _ (by omega : 20 ≤ d/16)

theorem within (h : Room m j d) (hx : x ∈ StatisticalMechanics.move (center 0 L p)
    (box (height L d))) : Block.index 0 L x ∈ Layout.inner m j d p := by
  have hw : (0:ℝ) < width L := Nat.cast_pos.mpr (Block.width_pos L)
  have ht := Block.tile_dist (Block.index_mem 0 L x)
  have hx' := (Block.mem_move_box ..).mp hx
  rw [← dist_eq_norm,height,Nat.cast_mul] at hx'
  have h₁ : 64 ≤ (d:ℝ) := by exact_mod_cast h.minimum
  have h₂ : (16:ℝ)*(↑(d/16:ℕ):ℝ) ≤ d := by exact_mod_cast (by omega : 16*(d/16) ≤ d)
  have h₃ : (L:ℝ) ≤ width L := Nat.cast_le.mpr (by unfold width; omega)
  apply h.within
  apply (mul_le_mul_iff_right₀ hw).mp
  rw [← Block.center_dist 0 L]
  linarith only [ht,hx',h₃,mul_le_mul_of_nonneg_right h₁ hw.le,
    mul_le_mul_of_nonneg_right h₂ hw.le,dist_triangle (center 0 L (Block.index 0 L x)) x
      (center 0 L p),dist_comm x (center 0 L (Block.index 0 L x))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation
end
