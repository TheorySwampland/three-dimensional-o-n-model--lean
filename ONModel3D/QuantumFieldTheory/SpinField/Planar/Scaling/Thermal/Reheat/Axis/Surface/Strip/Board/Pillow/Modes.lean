module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.State
import Mathlib.Tactic.FinCases

/-! The common heat budget suffices for every reflection on both angular densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four gluing)
open Filter StatisticalMechanics Matrix Optimize
open scoped MatrixOrder Matrix.Norms.L2Operator Classical

set_option synthInstance.maxSize 2048

variable (β : Length.Band)

variable (d a b c t L m : ℕ+) (g n : ℕ) {C r s ε : ℝ}

set_option maxHeartbeats 1200000 in
theorem inner_modes (w : ℕ+) (ht : t.val = 2*L.val+2*g) (hs : 0 < s)
    (hm : (m.val : ℝ) ≤ g*s) (hC : 0 ≤ C*r) (he : 0 ≤ ε*r)
    (h₀ : TimePrice β n d a b c L m four C r ε)
    (h₁ : Strip.Board.Space.Price β n t (2*d) m b w (Z β n d a b c t four) (Z β n d a w c t four) C r s ε) :
    Heat.Faces (Strip.Joint.Four.inside β d a b c L.val g n t) C r s ε := by
  let : NeZero (2*L.val+2*g) := ⟨(Nat.add_pos_left (Nat.mul_pos (by decide) L.pos) _).ne'⟩
  have ht' : t = Tile.duration L.val g := Subtype.ext ht
  subst t
  let t := Tile.duration L.val g
  let D := surface (alternate d a) (alternate b c) four
  let E := innerLabels d a b c L.val n
  let V := surface (alternate d a) (alternate w c) four
  let U := innerLabels d a w c L.val n
  have hz := Z_pos β n d a b c t four
  have hd (j : Fin 4) := rotated_data β D n L.val g E j t rfl
  suffices ∀ j : Fin 4, Heat.Modes ((Z β n d a b c t four)⁻¹ • rotated β D n L.val g E j) C r s ε from this
  intro j
  fin_cases j
  · exact Strip.Board.Double.modes β D n L t m g rfl hs hm h₀.active h₀.moment E
  · exact Strip.Board.Space.Price.modes β h₁ hs hz (Z_pos β n d a w c t four) (Strip.Board.Space.strip_profile β n t d)
      (Tile.innerEnd d L.val g n) (Strip.Board.Pillow.Tile.inner_sew β d a b c L.val g n)
      (Strip.Board.Pillow.Tile.inner_sew β d a w c L.val g n) (rotated_data β V n L.val g U 1 t rfl)
  · exact Space.product_modes (hd 2).1 (hd 2).2 hz
      (Strip.Board.Pillow.Tile.row_product β d a b c L.val g n) hC hs he
  · exact Space.product_modes (hd 3).1 (hd 3).2 hz
      (Strip.Board.Pillow.Tile.column_product β d a b c L.val g n) hC hs he

set_option maxHeartbeats 1800000 in
theorem outer_modes (v w x : ℕ+) (ht : t.val = 2*L.val+2*g) (hs : 0 < s)
    (hm : (m.val : ℝ) ≤ g*s) (h₀ : TimePrice β n d a b c L m fourᶜ C r ε)
    (h₁ : Strip.Board.Space.Price β n t (2*a) m b w (Z β n d a b c t fourᶜ) (Z β n d a w c t fourᶜ) C r s ε)
    (h₂ : Strip.Board.Space.Price β n t (2*d+2*a) m c x (Z β n d a b c t fourᶜ) (Z β n d a b x t fourᶜ) C r s ε)
    (h₃ : Strip.Board.Space.Price β n t (2*b+2*c) m a v (Z β n d a b c t fourᶜ) (Z β n d v b c t fourᶜ) C r s ε) :
    Heat.Faces (Strip.Joint.Four.outside β d a b c L.val g n t) C r s ε := by
  let : NeZero (2*L.val+2*g) := ⟨(Nat.add_pos_left (Nat.mul_pos (by decide) L.pos) _).ne'⟩
  have ht' : t = Tile.duration L.val g := Subtype.ext ht
  subst t
  let t := Tile.duration L.val g
  let D := surface (alternate d a) (alternate b c) fourᶜ
  let E := outerLabels d a b c L.val n
  have hz := Z_pos β n d a b c t fourᶜ
  have hd (a b c : ℕ+) (j : Fin 4) := rotated_data β
    (surface (alternate d a) (alternate b c) fourᶜ) n L.val g (outerLabels d a b c L.val n) j t rfl
  suffices ∀ j : Fin 4, Heat.Modes ((Z β n d a b c t fourᶜ)⁻¹ • rotated β D n L.val g E j) C r s ε from this
  intro j
  fin_cases j
  · exact Strip.Board.Double.modes β D n L t m g rfl hs hm h₀.active h₀.moment E
  · exact Strip.Board.Space.Price.modes β h₁ hs hz (Z_pos β n d a w c t fourᶜ) (Strip.Board.Space.strip_profile β n t a)
      (Strip.Board.Pillow.Tile.bandEnd β d a c L.val g n) (Strip.Board.Pillow.Tile.band_sew β d a b c L.val g n)
      (Strip.Board.Pillow.Tile.band_sew β d a w c L.val g n) (hd a w c 1)
  · exact Strip.Board.Space.Price.modes β h₂ hs hz (Z_pos β n d a b x t fourᶜ) (Strip.Board.Space.circle_profile β n t d a)
      (Strip.Board.Pillow.Tile.gapEnd β d a b L.val g n) (Strip.Board.Pillow.Tile.gap_sew β d a b c L.val g n)
      (Strip.Board.Pillow.Tile.gap_sew β d a b x L.val g n) (hd a b x 2)
  · exact Strip.Board.Space.Price.modes β h₃ hs hz (Z_pos β n d v b c t fourᶜ) (Strip.Board.Space.circle_profile β n t b c)
      (Strip.Board.Pillow.Tile.crossEnd β d b c L.val g n) (Strip.Board.Pillow.Tile.column_sew β d a b c L.val g n)
      (Strip.Board.Pillow.Tile.column_sew β d v b c L.val g n) (hd v b c 3)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow
end
