module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.State
import Mathlib.Tactic.FinCases

/-! Every spatial mirror and the time mirror act on the same two
normalized physical densities. Only a short trace and one heat
moment per mirror are needed at a fixed angular precision. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Matrix Optimize Pressure
open Pressure.Thermal.Pillow (alternate four)
open scoped Classical MatrixOrder Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

variable (d a b c t L m : ℕ+) (g n : ℕ) {C r s ε : ℝ}

set_option maxHeartbeats 1200000 in
theorem inner_modes (w : ℕ+) (ht : t.val = 2*L.val+2*g) (hs : 0 < s)
    (hm : (m.val : ℝ) ≤ g*s) (hC : 0 ≤ C*r) (he : 0 ≤ ε*r)
    (h₀ : TimePrice n d a b c L m four C r ε)
    (h₁ : Space.Price n t (2*d) m b w (Z n d a b c t four) (Z n d a w c t four) C r s ε) :
    Heat.Faces (Thermal.Joint.Four.inside d a b c L.val g n t) C r s ε := by
  let : NeZero (2*L.val+2*g) := ⟨(Nat.add_pos_left (Nat.mul_pos (by decide) L.pos) _).ne'⟩
  have ht' : t = Tile.duration L.val g := Subtype.ext ht
  subst t
  let t := Tile.duration L.val g
  let D := surface (alternate d a) (alternate b c) four
  let E := innerLabels d a b c L.val n
  let V := surface (alternate d a) (alternate w c) four
  let U := innerLabels d a w c L.val n
  have hz := Z_pos n d a b c t four
  have hd (j : Fin 4) := rotated_data D n L.val g E j t rfl
  suffices ∀ j : Fin 4, Heat.Modes ((Z n d a b c t four)⁻¹ • rotated D n L.val g E j) C r s ε from this
  intro j
  fin_cases j
  · exact D.modes n L t m g rfl hs hm h₀.active h₀.moment E
  · exact h₁.modes hs hz (Z_pos n d a w c t four) (Space.strip_profile n t d)
      (Tile.innerEnd d L.val g n) (Tile.inner_sew d a b c L.val g n)
      (Tile.inner_sew d a w c L.val g n) (rotated_data V n L.val g U 1 t rfl)
  · exact Space.product_modes (hd 2).1 (hd 2).2 hz
      (Tile.row_product d a b c L.val g n) hC hs he
  · exact Space.product_modes (hd 3).1 (hd 3).2 hz
      (Tile.column_product d a b c L.val g n) hC hs he

set_option maxHeartbeats 1800000 in
theorem outer_modes (v w x : ℕ+) (ht : t.val = 2*L.val+2*g) (hs : 0 < s)
    (hm : (m.val : ℝ) ≤ g*s) (h₀ : TimePrice n d a b c L m fourᶜ C r ε)
    (h₁ : Space.Price n t (2*a) m b w (Z n d a b c t fourᶜ) (Z n d a w c t fourᶜ) C r s ε)
    (h₂ : Space.Price n t (2*d+2*a) m c x (Z n d a b c t fourᶜ) (Z n d a b x t fourᶜ) C r s ε)
    (h₃ : Space.Price n t (2*b+2*c) m a v (Z n d a b c t fourᶜ) (Z n d v b c t fourᶜ) C r s ε) :
    Heat.Faces (Thermal.Joint.Four.outside d a b c L.val g n t) C r s ε := by
  let : NeZero (2*L.val+2*g) := ⟨(Nat.add_pos_left (Nat.mul_pos (by decide) L.pos) _).ne'⟩
  have ht' : t = Tile.duration L.val g := Subtype.ext ht
  subst t
  let t := Tile.duration L.val g
  let D := surface (alternate d a) (alternate b c) fourᶜ
  let E := outerLabels d a b c L.val n
  have hz := Z_pos n d a b c t fourᶜ
  have hd (a b c : ℕ+) (j : Fin 4) := rotated_data
    (surface (alternate d a) (alternate b c) fourᶜ) n L.val g (outerLabels d a b c L.val n) j t rfl
  suffices ∀ j : Fin 4, Heat.Modes ((Z n d a b c t fourᶜ)⁻¹ • rotated D n L.val g E j) C r s ε from this
  intro j
  fin_cases j
  · exact D.modes n L t m g rfl hs hm h₀.active h₀.moment E
  · exact h₁.modes hs hz (Z_pos n d a w c t fourᶜ) (Space.strip_profile n t a)
      (Tile.bandEnd d a c L.val g n) (Tile.band_sew d a b c L.val g n)
      (Tile.band_sew d a w c L.val g n) (hd a w c 1)
  · exact h₂.modes hs hz (Z_pos n d a b x t fourᶜ) (Space.circle_profile n t d a)
      (Tile.gapEnd d a b L.val g n) (Tile.gap_sew d a b c L.val g n)
      (Tile.gap_sew d a b x L.val g n) (hd a b x 2)
  · exact h₃.modes hs hz (Z_pos n d v b c t fourᶜ) (Space.circle_profile n t b c)
      (Tile.crossEnd d b c L.val g n) (Tile.column_sew d a b c L.val g n)
      (Tile.column_sew d v b c L.val g n) (hd v b c 3)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
