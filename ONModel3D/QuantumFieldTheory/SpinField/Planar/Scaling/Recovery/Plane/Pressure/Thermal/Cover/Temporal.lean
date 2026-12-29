module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Cover.Vertical

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Near a time seam, positive-radius boxes must avoid a corner in at
least one coordinate. Each annular layer uses a bounded number of boxes. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open Finset
open scoped BigOperators

namespace Temporal

def bare (W H : ℕ) : Finset (Piece W H) := rectangle (fun _ => Axis.bare_mem) (fun _ => Axis.bare_mem) 0

def horizontal (W H r : ℕ) : Finset (Piece W H) := rectangle (fun _ => Axis.strip_mem (r := r)) (fun _ => Axis.edge_mem (r := r)) r

def vertical (W H r : ℕ) : Finset (Piece W H) := rectangle (fun _ => Axis.edge_mem (r := r)) (fun _ => Axis.strip_mem (r := r)) r

def layer (W H r : ℕ) : Finset (Piece W H) := horizontal W H r ∪ vertical W H r

def topVertical (W H r : ℕ) : Finset (Piece W H) := rectangle (fun _ => Axis.whole_mem (r := r)) (fun _ => Axis.middle_mem (r := r)) r

def top (W H r : ℕ) : Finset (Piece W H) := Vertical.top W H r ∪ topVertical W H r

def pieces (W H k : ℕ) : Finset (Piece W H) := strata k (bare W H) (top W H (2^k)) (fun j => layer W H (2^j))

theorem card_bare (W H : ℕ) : (bare W H).card ≤ 256 :=
  (card_rectangle _ _ _).trans (Nat.mul_le_mul (Axis.card_bare W) (Axis.card_bare H))

theorem card_layer (W H : ℕ) {r : ℕ} (hr : 0 < r) : (layer W H r).card ≤ 2312 := by
  have hx : (horizontal W H r).card ≤ 34*34 :=
    (card_rectangle _ _ _).trans (Nat.mul_le_mul (Axis.card_strip W hr) (Axis.card_edge H hr))
  have hy : (vertical W H r).card ≤ 34*34 :=
    (card_rectangle _ _ _).trans (Nat.mul_le_mul (Axis.card_edge W hr) (Axis.card_strip H hr))
  exact (card_union_le _ _).trans ((Nat.add_le_add hx hy).trans_eq (by decide))

theorem card_top (W H : ℕ) {r : ℕ} (hr : 0 < r) (hW : r ≤ W) (hH : r ≤ H) :
    ((top W H r).card : ℝ) ≤ 8*((W:ℝ)*H/(r:ℝ)^2) := by
  have hV : ((topVertical W H r).card : ℝ) ≤ 4*((W:ℝ)*H/(r:ℝ)^2) := by
    calc
      _ ≤ ((Axis.whole W r).card : ℝ) * ((Axis.middle H r).card : ℝ) := by
        exact_mod_cast card_rectangle (fun _ => Axis.whole_mem (N := W) (r := r)) (fun _ => Axis.middle_mem (N := H)) r
      _ ≤ (2*(W:ℝ)/r) * (2*(H:ℝ)/r) := mul_le_mul (Axis.card_whole hr hW)
        (Axis.card_middle H hr) (Nat.cast_nonneg _) (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      _ = _ := by rw [pow_two,div_mul_div_comm]; ring
  calc
    _ ≤ ((Vertical.top W H r).card : ℝ) + (topVertical W H r).card := by exact_mod_cast card_union_le _ _
    _ ≤ _ := by linarith only [Vertical.card_top W H hr hH,hV]

theorem covers {W H k x y : ℕ} (hx : x < W) (hy : y < H) :
    ∃ p ∈ pieces W H k, p.Covers (x,y) := by
  let dx := Axis.depth W x
  let dy := Axis.depth H y
  let d := max dx dy
  by_cases hd : d < 8
  · obtain ⟨p,hp,hx',hy',hr⟩ := rectangle_center (fun _ => Axis.bare_mem) (fun _ => Axis.bare_mem) 0
      (Axis.bare_cover hx ((le_max_left dx dy).trans_lt hd))
      (Axis.bare_cover hy ((le_max_right dx dy).trans_lt hd))
    exact ⟨p,mem_strata.mpr (.inl (.inl hp)),by dsimp only [Piece.Covers]; omega⟩
  by_cases hlarge : 8*2^k ≤ d
  · have hr : 0 < (2:ℕ)^k := pow_pos (by decide) _
    rcases le_max_iff.mp hlarge with hdx | hdy
    · obtain ⟨p,hp,hc⟩ := rectangle_covers (fun _ => Axis.middle_mem) (fun _ => Axis.whole_mem) (2^k)
        ((Axis.middle_cover hr hx hdx).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
        ((Axis.whole_cover hr hy).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
      exact ⟨p,mem_strata.mpr (.inr (mem_union_left _ hp)),hc⟩
    · obtain ⟨p,hp,hc⟩ := rectangle_covers (fun _ => Axis.whole_mem) (fun _ => Axis.middle_mem) (2^k)
        ((Axis.whole_cover hr hx).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
        ((Axis.middle_cover hr hy hdy).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
      exact ⟨p,mem_strata.mpr (.inr (mem_union_right _ hp)),hc⟩
  · obtain ⟨j,hj,hlo,hhi⟩ := Axis.level (Nat.le_of_not_gt hd) (Nat.lt_of_not_ge hlarge)
    have hr : 0 < (2:ℕ)^j := pow_pos (by decide) _
    rcases le_max_iff.mp hlo with hdx | hdy
    · obtain ⟨p,hp,hc⟩ := rectangle_covers (fun _ => Axis.strip_mem) (fun _ => Axis.edge_mem) (2^j)
        ((Axis.strip_cover hr hx hdx ((le_max_left dx dy).trans_lt hhi)).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
        ((Axis.edge_cover hr hy ((le_max_right dx dy).trans_lt hhi)).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
      exact ⟨p,mem_strata.mpr (.inl (.inr ⟨j,hj,mem_union_left _ hp⟩)),hc⟩
    · obtain ⟨p,hp,hc⟩ := rectangle_covers (fun _ => Axis.edge_mem) (fun _ => Axis.strip_mem) (2^j)
        ((Axis.edge_cover hr hx ((le_max_left dx dy).trans_lt hhi)).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
        ((Axis.strip_cover hr hy hdy ((le_max_right dx dy).trans_lt hhi)).imp fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩)
      exact ⟨p,mem_strata.mpr (.inl (.inr ⟨j,hj,mem_union_right _ hp⟩)),hc⟩

theorem valid {W H k : ℕ} {p : Piece W H} (hp : p ∈ pieces W H k) : p.r ≤ 2^k ∧ p.Temporal := by
  rcases mem_strata.mp hp with (hp | ⟨j,hj,hp⟩) | hp
  · have he := (mem_rectangle (hX := fun _ => Axis.bare_mem) (hY := fun _ => Axis.bare_mem) hp).2.2
    exact ⟨by rw [he]; exact Nat.zero_le _,fun hr => by omega⟩
  · rcases mem_union.mp hp with hp | hp
    · obtain ⟨hx,_,hr⟩ := mem_rectangle (hX := fun _ => Axis.strip_mem) (hY := fun _ => Axis.edge_mem) hp
      exact ⟨hr.trans_le (Nat.pow_le_pow_right (by decide) hj.le),fun _ => .inl (by rw [hr]; exact Axis.strip_safe hx)⟩
    · obtain ⟨_,hy,hr⟩ := mem_rectangle (hX := fun _ => Axis.edge_mem) (hY := fun _ => Axis.strip_mem) hp
      exact ⟨hr.trans_le (Nat.pow_le_pow_right (by decide) hj.le),fun _ => .inr (by rw [hr]; exact Axis.strip_safe hy)⟩
  · rcases mem_union.mp hp with hp | hp
    · obtain ⟨hx,_,hr⟩ := mem_rectangle (hX := fun _ => Axis.middle_mem) (hY := fun _ => Axis.whole_mem) hp
      exact ⟨hr.le,fun _ => .inl (by rw [hr]; exact Axis.middle_safe hx)⟩
    · obtain ⟨_,hy,hr⟩ := mem_rectangle (hX := fun _ => Axis.whole_mem) (hY := fun _ => Axis.middle_mem) hp
      exact ⟨hr.le,fun _ => .inr (by rw [hr]; exact Axis.middle_safe hy)⟩

theorem card_pieces (W H k : ℕ) (hW : 16*2^k ≤ W) (hH : 16*2^k ≤ H) :
    ((pieces W H k).card : ℝ) ≤ 4096*((k:ℝ) + (W:ℝ)*H/((2^k : ℕ) : ℝ)^2 + 1) := by
  have hl : (∑ j ∈ range k, ((layer W H (2^j)).card : ℝ)) ≤ (k:ℝ)*2312 := by
    exact (sum_le_sum (fun j _ => (show ((layer W H (2^j)).card : ℝ) ≤ 2312 by
      exact_mod_cast card_layer W H (pow_pos (by decide) j)))).trans_eq (by simp)
  have hb : ((bare W H).card : ℝ) ≤ 256 := by exact_mod_cast card_bare W H
  have ht := card_top W H (pow_pos (by decide : 0 < (2:ℕ)) k) (show 2^k ≤ W by omega) (show 2^k ≤ H by omega)
  refine (card_strata k (bare W H) (top W H (2^k)) (fun j => layer W H (2^j))).trans ?_
  linarith only [hb,hl,ht,show 0 ≤ (k:ℝ) by positivity,
    show 0 ≤ (W:ℝ)*H/((2^k : ℕ) : ℝ)^2 by positivity]

end Temporal

theorem temporal_cover (W H k : ℕ) (hW : 16*2^k ≤ W) (hH : 16*2^k ≤ H) :
    ∃ ps : Finset (Piece W H), (∀ x < W, ∀ y < H, ∃ p ∈ ps, p.Covers (x,y)) ∧
      (∀ p ∈ ps, p.r ≤ 2^k ∧ p.Temporal) ∧
      ((ps.card : ℝ) ≤ 4096*((k:ℝ) + (W:ℝ)*H/((2^k : ℕ) : ℝ)^2 + 1)) :=
  ⟨Temporal.pieces W H k,fun _ hx _ hy => Temporal.covers hx hy,fun _ => Temporal.valid,Temporal.card_pieces W H k hW hH⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
