module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Region
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Upper and lower lattice counts around an arbitrary physical
center. The only rounding error in its location is half of one
lattice step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump

open StatisticalMechanics StatisticalMechanics.PhaseDiagram.Pressure
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm phase_bound)
open Block (width)
open Piece (Position)

variable {L : ℕ} {p : Position} {c i x : Site} {R t : ℝ}

def anchor (c : Site) (L : ℕ) (i : Site) (p : Position) :=
  Block.center c L i + nearest ((width L : ℝ) • p)

def around (c : Site) (L : ℕ) (i : Site) (p : Position) (R : ℝ) :=
  move (anchor c L i p) (box ⌊R * width L⌋₊)

def ratio (L : ℕ) (s : Finset Site) := (s.card : ℝ) / (width L : ℝ)^3

theorem round (c : Site) (L : ℕ) (i x : Site) (p : Position) :
    |‖x - anchor c L i p‖ - width L * ‖point c L i x - p‖| ≤ 1 / 2 := by
  let y := (width L : ℝ) • p
  let z := embed (x - Block.center c L i)
  have hp : 0 < (width L : ℝ) := Nat.cast_pos.mpr (Block.width_pos L)
  have he : ‖z-y‖ = width L * ‖point c L i x - p‖ := by
    have h : z-y = (width L : ℝ) • (point c L i x - p) := by
      rw [smul_sub,point,smul_inv_smul₀ hp.ne']
    rw [h,norm_smul,Real.norm_of_nonneg hp.le]
  have hx : ‖x - anchor c L i p‖ = ‖z - embed (nearest y)‖ := by
    unfold z
    rw [← map_sub,embed_norm,anchor,sub_sub]
  rw [hx,← he]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact phase_bound y

theorem lower_in (hR : 3*t < R) (ht : 0 < t) (hL : 1 ≤ t * width L)
    (hx : x ∈ around c L i p (R-2*t)) :
    ‖point c L i x - p‖ ≤ R - t := by
  have hp : 0 < (width L : ℝ) := Nat.cast_pos.mpr (Block.width_pos L)
  have h := ((Block.mem_move_box ..).mp hx).trans (Nat.floor_le
    (mul_nonneg (by linarith only [hR,ht] : 0 ≤ R-2*t) hp.le))
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,(abs_le.mp (round c L i x p)).1,hL]

theorem upper_in (hL : 1 ≤ t * width L)
    (hx : ‖point c L i x - p‖ ≤ R) : x ∈ around c L i p (R+t) := by
  have hp : 0 < (width L : ℝ) := Nat.cast_pos.mpr (Block.width_pos L)
  rw [around,Block.mem_move_box]
  obtain ⟨k,hk⟩ := Stiffness.Twist.norm_eq_natCast (x - anchor c L i p)
  rw [hk]
  refine Nat.cast_le.mpr (Nat.le_floor ?_)
  rw [← hk]
  linarith only [mul_le_mul_of_nonneg_left hx hp.le,(abs_le.mp (round c L i x p)).2,hL]

theorem ratio_around (c : Site) (L : ℕ) (i : Site) (p : Position) (R : ℝ) :
    ratio L (around c L i p R) =
      ((2 * (⌊R * width L⌋₊ : ℝ) + 1) / (width L : ℝ)) ^ 3 := by
  rw [ratio,around,move,Finset.card_map,box_card,div_pow]
  push_cast
  rfl

theorem ratio_bounds (c : Site) (i : Site) (p : Position)
    (hR : 3*t < R) (ht : 0 < t) (hL : 1 ≤ t * width L) :
    (2 * (R-3*t))^3 ≤ ratio L (around c L i p (R-2*t)) ∧
    ratio L (around c L i p (R+t)) ≤ (2 * (R+2*t))^3 := by
  have hp : 0 < (width L : ℝ) := Nat.cast_pos.mpr (Block.width_pos L)
  have hu : 0 < R := by linarith only [hR,ht]
  rw [ratio_around,ratio_around]
  constructor
  · refine pow_le_pow_left₀ (mul_nonneg zero_le_two (sub_nonneg.mpr hR.le))
      ((le_div_iff₀ hp).mpr ?_) _
    linarith only [Nat.lt_floor_add_one ((R-2*t) * width L),hL]
  refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr ?_) _
  linarith only [Nat.floor_le (show 0 ≤ (R+t)*width L by positivity),hL]

theorem ratio_mono {s u : Finset Site} (L : ℕ) (h : s ⊆ u) : ratio L s ≤ ratio L u :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump
end
