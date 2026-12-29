module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Cover.Axis
import Mathlib.Algebra.Field.GeomSum

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The vertical seam uses horizontal safety strips and a full mesh in
the uninterrupted direction. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open Finset

namespace Vertical

def bare (W H : ℕ) : Finset (Piece W H) := rectangle (fun _ => Axis.bare_mem) (fun _ => mem_range.mp) 0

def layer (W H r : ℕ) : Finset (Piece W H) := rectangle (fun _ => Axis.strip_mem (r := r)) (fun _ => Axis.whole_mem (r := r)) r

def top (W H r : ℕ) : Finset (Piece W H) := rectangle (fun _ => Axis.middle_mem (r := r)) (fun _ => Axis.whole_mem (r := r)) r

def pieces (W H k : ℕ) : Finset (Piece W H) := strata k (bare W H) (top W H (2^k)) (fun j => layer W H (2^j))

theorem card_bare (W H : ℕ) : (bare W H).card ≤ 16*H := by
  refine (card_rectangle _ _ _).trans ?_
  rw [card_range]
  exact Nat.mul_le_mul_right H (Axis.card_bare W)

theorem card_layer (W H : ℕ) {r : ℕ} (hr : 0 < r) (hH : r ≤ H) :
    ((layer W H r).card : ℝ) ≤ 68*(H : ℝ)/r := by
  calc
    _ ≤ ((Axis.strip W r).card : ℝ) * ((Axis.whole H r).card : ℝ) := by
      exact_mod_cast card_rectangle (fun _ => Axis.strip_mem (N := W) (r := r)) (fun _ => Axis.whole_mem (N := H) (r := r)) r
    _ ≤ 34 * (2*(H:ℝ)/r) := mul_le_mul (by exact_mod_cast Axis.card_strip W hr)
      (Axis.card_whole hr hH) (Nat.cast_nonneg _) (by norm_num)
    _ = _ := by ring

theorem card_top (W H : ℕ) {r : ℕ} (hr : 0 < r) (hH : r ≤ H) :
    ((top W H r).card : ℝ) ≤ 4*((W:ℝ)*H/(r:ℝ)^2) := by
  calc
    _ ≤ ((Axis.middle W r).card : ℝ) * ((Axis.whole H r).card : ℝ) := by
      exact_mod_cast card_rectangle (fun _ => Axis.middle_mem (N := W) (r := r)) (fun _ => Axis.whole_mem (N := H) (r := r)) r
    _ ≤ (2*(W:ℝ)/r) * (2*(H:ℝ)/r) := mul_le_mul (Axis.card_middle W hr)
      (Axis.card_whole hr hH) (Nat.cast_nonneg _) (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    _ = _ := by rw [pow_two,div_mul_div_comm]; ring

theorem covers {W H k x y : ℕ} (hx : x < W) (hy : y < H) :
    ∃ p ∈ pieces W H k, p.Covers (x,y) := by
  let d := Axis.depth W x
  by_cases hd : d < 8
  · obtain ⟨p,hp,hx',hy',hr⟩ := rectangle_center (fun _ => Axis.bare_mem)
      (fun _ => mem_range.mp) 0 (Axis.bare_cover hx hd) (mem_range.mpr hy)
    exact ⟨p,mem_strata.mpr (.inl (.inl hp)),by dsimp only [Piece.Covers]; omega⟩
  by_cases hlarge : 8*2^k ≤ d
  · have hr : 0 < (2:ℕ)^k := pow_pos (by decide) _
    obtain ⟨p,hp,hc⟩ := rectangle_covers (fun _ => Axis.middle_mem) (fun _ => Axis.whole_mem) (2^k)
      ((Axis.middle_cover hr hx hlarge).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
      ((Axis.whole_cover hr hy).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
    exact ⟨p,mem_strata.mpr (.inr hp),hc⟩
  · obtain ⟨j,hj,hlo,hhi⟩ := Axis.level (Nat.le_of_not_gt hd) (Nat.lt_of_not_ge hlarge)
    have hr : 0 < (2:ℕ)^j := pow_pos (by decide) _
    obtain ⟨p,hp,hc⟩ := rectangle_covers (fun _ => Axis.strip_mem) (fun _ => Axis.whole_mem) (2^j)
      ((Axis.strip_cover hr hx hlo hhi).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
      ((Axis.whole_cover hr hy).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
    exact ⟨p,mem_strata.mpr (.inl (.inr ⟨j,hj,hp⟩)),hc⟩

theorem valid {W H k : ℕ} {p : Piece W H} (hp : p ∈ pieces W H k) : p.r ≤ 2^k ∧ p.Vertical := by
  rcases mem_strata.mp hp with (hp | ⟨j,hj,hp⟩) | hp
  · have he := (mem_rectangle (hX := fun _ => Axis.bare_mem) (hY := fun _ => mem_range.mp) hp).2.2
    exact ⟨by rw [he]; exact Nat.zero_le _,fun hr => by omega⟩
  · obtain ⟨hx,_,hr⟩ := mem_rectangle (hX := fun _ => Axis.strip_mem) (hY := fun _ => Axis.whole_mem) hp
    exact ⟨hr.trans_le (Nat.pow_le_pow_right (by decide) hj.le),fun _ => by rw [hr]; exact Axis.strip_safe hx⟩
  · obtain ⟨hx,_,hr⟩ := mem_rectangle (hX := fun _ => Axis.middle_mem) (hY := fun _ => Axis.whole_mem) hp
    exact ⟨hr.le,fun _ => by rw [hr]; exact Axis.middle_safe hx⟩

theorem card_pieces (W H k : ℕ) (hH : 16*2^k ≤ H) :
    ((pieces W H k).card : ℝ) ≤ 4096*((H:ℝ) + (W:ℝ)*H/((2^k : ℕ) : ℝ)^2 + 1) := by
  have hL : (2:ℕ)^k ≤ H := by omega
  have hgeom : (∑ j ∈ range k, ((2:ℝ)^j)⁻¹) ≤ 2 := by
    simp_rw [← inv_pow]
    rw [geom_sum_eq (by norm_num : (2:ℝ)⁻¹ ≠ 1)]
    have h : 0 ≤ ((2:ℝ)⁻¹)^k := pow_nonneg (inv_nonneg.mpr zero_le_two) _
    calc
      _ = 2 * (1 - ((2:ℝ)⁻¹)^k) := by ring
      _ ≤ _ := by linarith
  have hl : (∑ j ∈ range k, ((layer W H (2^j)).card : ℝ)) ≤ 136*(H:ℝ) := by
    calc
      _ ≤ ∑ j ∈ range k, 68*(H:ℝ)/((2:ℝ)^j) := by
        refine sum_le_sum fun j hj => ?_
        have hJ : (2:ℕ)^j ≤ H := (Nat.pow_le_pow_right (by decide) (mem_range.mp hj).le).trans hL
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using card_layer W H (pow_pos (by decide) j) hJ
      _ = (68*(H:ℝ)) * ∑ j ∈ range k, ((2:ℝ)^j)⁻¹ := by simp only [div_eq_mul_inv,mul_sum]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hgeom (show 0 ≤ 68*(H:ℝ) by positivity)]
  have hb : ((bare W H).card : ℝ) ≤ 16*(H:ℝ) := by exact_mod_cast card_bare W H
  have ht := card_top W H (pow_pos (by decide : 0 < (2:ℕ)) k) hL
  refine (card_strata k (bare W H) (top W H (2^k)) (fun j => layer W H (2^j))).trans ?_
  linarith only [hb,hl,ht,show 0 ≤ (H:ℝ) by positivity,
    show 0 ≤ (W:ℝ)*H/((2^k : ℕ) : ℝ)^2 by positivity]

end Vertical

theorem vertical_cover (W H k : ℕ) (hH : 16*2^k ≤ H) :
    ∃ ps : Finset (Piece W H), (∀ x < W, ∀ y < H, ∃ p ∈ ps, p.Covers (x,y)) ∧
      (∀ p ∈ ps, p.r ≤ 2^k ∧ p.Vertical) ∧
      ((ps.card : ℝ) ≤ 4096*((H:ℝ) + (W:ℝ)*H/((2^k : ℕ) : ℝ)^2 + 1)) :=
  ⟨Vertical.pieces W H k,fun _ hx _ hy => Vertical.covers hx hy,fun _ => Vertical.valid,Vertical.card_pieces W H k hH⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
