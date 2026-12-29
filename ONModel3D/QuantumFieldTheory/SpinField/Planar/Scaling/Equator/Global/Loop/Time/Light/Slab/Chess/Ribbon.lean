module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Pattern
import Mathlib.Algebra.Star.BigOperators

/-! # Disseminating and reducing a marked strip of cells -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


variable {S : Type*} {k l m n : ℕ} [NeZero m] [NeZero n]

def single (m : ℕ) (f : ZMod n → Box S k l → ℂ) : Mark S k l m n :=
  fun a => if a = 0 then f else 1

def tile (r : ℕ) [NeZero r] (f : ZMod n → Box S k l → ℂ) : Mark S k l (2*r) n :=
  fun a b x => if a.val % 2 = 0 then star (f b (x ∘ Fin.rev)) else f b x

namespace Model

omit [NeZero m] in
theorem single_line (f : ZMod n → Box S k l → ℂ) :
    (fun a => line (single m f a)) = Chain.single m (line f) := by
  funext a
  by_cases h : a = 0
  · simp only [single, Chain.single, ite_eq_left h]
  · simp only [single, Chain.single, ite_eq_right h, line_one]

variable [Fintype S] [DecidableEq S] (D : Model S)

theorem tile_line (r : ℕ) [NeZero r] (f : ZMod n → Box S k l → ℂ) :
    (fun a => line (tile r f a)) = (D.strip k l n).tile r (line f) := by
  funext a x
  by_cases h : a.val % 2 = 0
  · simp only [tile, Chain.tile, ite_eq_left h, Chain.mirror,line,strip,column_reverse,
      Function.comp_def, star_prod]
  · simp only [tile, Chain.tile, ite_eq_right h,line]

theorem total_single (m : ℕ) [NeZero m] (f : ZMod n → Box S k l → ℂ) :
    D.total (single m f) = (D.strip k l n).partition (Chain.single m (line f)) := by
  rw [total_eq,single_line]

theorem total_tile (r : ℕ) [NeZero r] (f : ZMod n → Box S k l → ℂ) :
    D.total (tile r f) = (D.strip k l n).partition ((D.strip k l n).tile r (line f)) := by
  rw [total_eq,D.tile_line]

theorem distribute (j : ℕ) (f : ZMod n → Box S k l → ℂ) :
    let r := 2^j
    ‖D.total (single (2*r) f)‖^(2*r) ≤
      ‖D.total (tile r f)‖ * ‖D.total (1 : Mark S k l (2*r) n)‖^(2*r-1) := by
  dsimp only
  rw [D.total_single,D.total_tile,D.total_eq_one]
  exact (D.strip k l n).disseminate j (line f)

theorem shrink (r : ℕ) [NeZero r] (f : ZMod n → Box S k l → ℂ) :
    ‖D.total (tile r f)‖ ≤ ‖D.total (tile 1 f)‖^r := by
  rw [D.total_tile,D.total_tile]
  exact (D.strip k l n).reduce r (line f)

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
