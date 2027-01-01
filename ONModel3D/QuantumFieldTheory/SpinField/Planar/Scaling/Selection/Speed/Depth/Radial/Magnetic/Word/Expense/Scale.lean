module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the preceding diameter by integer division. Both ring supports and all their microscopic tiles stay on the required side of each physical wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Critical hiding halfTurn
open Finset Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center region)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Survey (thickness extentBox)
open Layout (smallBox budget depth cell reach inner outer hub)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m j d L b t r g : ℕ}
    {K : Channel (width m) A} {p x : Site}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "R" => Layout.report m j d p
local notation "c" => Entry.cost 1 j

namespace Position

variable (h : Position m j d p)
include h

theorem offset {y : Site} (hy : ‖y-p‖ ≤ 4 * (width m:ℝ)) : y ∈ Layout.inner m j d p := by
  have he := h.room.fits
  have hh := (Nat.le_mul_of_pos_right (width m * 32)
    (Layout.Room.positive j)).trans ((Nat.mul_assoc _ _ _).le.trans he)
  refine h.room.within (hy.trans ?_)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  exact_mod_cast (by omega : 4*width m*8 ≤ d)

theorem subposition (hr : r ≤ d) (hs : width m * (32*thickness 4 j) ≤ r) :
    Position m j r p :=
  ⟨⟨h.room.base,hs⟩,hr.trans h.upper,h.nearby,h.large⟩

theorem nested (hr : Position m j r p) (hs : 4*r ≤ d) :
    outer m j r p ⊆ Layout.inner m j d p := by
  intro y hy
  have h₁ : (4:ℝ)*r ≤ d := by exact_mod_cast hs
  exact h.room.within ((hr.room.limit hy).trans (by linarith only [h₁]))

omit h in
theorem narrow : Layout.inner m j d p ⊆ outer m j d p := by
  unfold Layout.inner outer
  exact Finset.map_subset_map.mpr (Critical.Cut.box_subset
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_le_self ..)) _))

theorem tile (L : ℕ) :
    ∀ i ∈ (outer m j d p : Set Site), ↑(Block.tile 0 L i) ⊆
      (StatisticalMechanics.move (center 0 L p) (box (d*width L)) : Set Site) := by
  intro i hi x hx
  have hh := Block.tile_dist (show x ∈ Block.tile 0 L i from hx)
  have he := mul_le_mul_of_nonneg_left (h.room.limit hi) (Nat.cast_nonneg (α := ℝ) (width L))
  have hw : (L:ℝ) ≤ width L := Nat.cast_le.mpr (by unfold width; omega)
  have hd : (64:ℝ) ≤ d := by exact_mod_cast h.room.minimum
  rw [Finset.mem_coe,Block.mem_move_box,← dist_eq_norm,Nat.cast_mul]
  refine (dist_triangle x (center 0 L i) (center 0 L p)).trans ?_
  rw [Block.center_dist]
  linarith only [hh,he,hw,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (width L)),
    Nat.cast_nonneg (α := ℝ) (width L)]

theorem hidden (L : ℕ) :
    ∀ i ∈ (Layout.inner m j d p : Set Site)ᶜ, ↑(Block.tile 0 L i) ⊆
      (StatisticalMechanics.move (center 0 L p) (box (TreeJet.Elevation.height L d)) :
        Set Site)ᶜ := by
  intro i hi x hx he
  have hh := Elevation.within h.room he
  rw [Block.mem_tile.mp hx] at hh
  exact hi hh

theorem near_previous (hc : Meet.Mixing.Interior K) (hr : Position m j r p)
    (hs : 4*r ≤ d) :
    Entry.Single K j c S ↑(Layout.inner m j d p) (Layout.report m j r p) :=
  (hr.packet hc).mono (Finset.coe_subset.mpr (h.nested hr hs)) le_rfl

theorem mass {q n : ℕ} (hb : (width m^q)^n ≤ d) : q*n ≤ j+1 := by
  rw [← pow_mul] at hb
  exact (Nat.pow_le_pow_iff_right h.room.base).mp
    (hb.trans (h.upper.trans_eq (pow_succ' (width m) j).symm))

end Position

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
