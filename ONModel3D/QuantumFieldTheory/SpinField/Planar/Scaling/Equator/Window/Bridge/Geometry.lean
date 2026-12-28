module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Average
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Row

/-! The two side bands lie strictly apart. A local cube shrunk
from the distance to the exact record fits on either side, with
a power cost charged only to that endpoint. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open StatisticalMechanics Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad mem_box_iff rad_eq_zero)
open NonGaussian.Charge.Tail (radius_sub)
open Ramp (Gap ball)

variable {c x y : Site} {r m : ℕ} {S J : Finset Site}

theorem displacement (x y : Site) : (rad (x - y) : ℝ) = dist x y := by
  rw [← radius_sub]
  have h (z : Site) : rad z = NonGaussian.Charge.Tail.radius z :=
    le_antisymm (mem_box_iff.mp (NonGaussian.Charge.Tail.radius_le.mp le_rfl))
      (NonGaussian.Charge.Tail.radius_le.mpr (mem_box_iff.mpr le_rfl))
  rw [h]

theorem in_cube : x ∈ move c (box r) ↔ dist x c ≤ r := by
  have he : x ∈ move c (box r) ↔ x - c ∈ box r := by
    simpa using (mem_move (Λ := box r) c (x-c))
  rw [he,mem_box_iff,← Nat.cast_le (α := ℝ),displacement]

theorem in_ball {a : ℝ} (ha : 0 ≤ a) : x ∈ ball c r a ↔ dist x c ≤ a * r := by
  rw [ball,in_cube,← displacement,Nat.cast_le,Nat.le_floor_iff (by positivity)]

theorem wings (g : Gap c r J) {N : ℝ} (hN : 1 ≤ N) (hw : 1 / g.width ≤ N)
    (hx : x ∈ g.left.band) (hy : y ∈ g.right.band) :
    (r:ℝ) / (2*N) ≤ dist x y := by
  have h₀ : 0 ≤ g.low := zero_le_one.trans (g.one.trans g.first.le)
  have h₁ : 0 ≤ g.high := h₀.trans g.second.le
  have hl : dist x c ≤ g.low*r := (in_ball h₀).mp (mem_sdiff.mp hx).1
  have hh : g.high*r < dist y c :=
    lt_of_not_ge (mt (in_ball h₁).mpr (mem_sdiff.mp hy).2)
  have he : g.high - g.low = 3/4 * g.width := by
    unfold Ramp.Gap.high Ramp.Gap.low Ramp.Gap.width
    ring
  have hs : g.width*r ≤ 2 * dist x y := by
    have h := dist_triangle y x c
    rw [dist_comm y x] at h
    linarith only [congrArg (· * (r:ℝ)) he, hl, hh, h,
      mul_nonneg g.width_pos.le (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hp := mul_le_mul_of_nonneg_right ((div_le_iff₀ g.width_pos).mp hw)
    (Nat.cast_nonneg r : (0:ℝ) ≤ r)
  rw [div_le_iff₀ (by positivity : 0 < 2*N)]
  linarith only [hp,mul_le_mul_of_nonneg_left hs (zero_le_one.trans hN)]

def room (r m : ℕ) (S : Finset Site) (x : Site) := radius r S x / m

theorem room_mul (r m : ℕ) (S : Finset Site) (x : Site) :
    room r m S x * m ≤ r :=
  (Nat.div_mul_le_self (radius r S x) m).trans (radius_le r S x)

theorem room_le (r m : ℕ) (S : Finset Site) (x : Site) : room r m S x ≤ r :=
  (Nat.div_le_self ..).trans (radius_le r S x)

theorem radius_pos (hr : 1 ≤ r) (hx : x ∉ S) : 0 < radius r S x := by
  have hm : radius r S x ∈ distances r S x := min'_mem _ _
  rcases mem_insert.mp hm with he|he
  · exact he.symm ▸ hr
  obtain ⟨y,hy,he⟩ := mem_image.mp he
  rw [← he]
  exact Nat.pos_of_ne_zero fun h => hx ((sub_eq_zero.mp (rad_eq_zero.mp h)).symm ▸ hy)

theorem room_free (hr : 1 ≤ r) (hm : 2 ≤ m) (hx : x ∉ S) :
    Disjoint S (move x (box (room r m S x))) := by
  refine disjoint_left.mpr fun y hy hz => ?_
  have h := Nat.div_lt_self (radius_pos hr hx) hm
  have ht := in_cube.mp hz
  rw [dist_comm,← displacement,Nat.cast_le] at ht
  exact (Nat.not_le_of_lt h) ((radius_dist r x hy).trans ht)

theorem room_separation (g : Gap c r J) (S : Finset Site) {N : ℝ} (hN : 1 ≤ N)
    (hr : 8*N ≤ r) (hm : 16*N ≤ m) (hw : 1 / g.width ≤ N)
    (hx : x ∈ g.left.band) (hy : y ∈ g.right.band) :
    (room r m S x : ℝ) + 1 + room r m S y < dist x y := by
  have hb (x : Site) : room r m S x * (16*N) ≤ r := by
    refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast room_mul r m S x
  refine lt_of_lt_of_le ?_ (wings g hN hw hx hy)
  rw [lt_div_iff₀ (by positivity : 0 < 2*N)]
  linarith only [hb x,hb y,hr,hN]

theorem room_ratio (hr : 1 ≤ r) (hm : 2 ≤ m) (hx : x ∉ S) :
    ((r:ℝ)+1) / (room r m S x + 1 : ℝ) ≤ 2*m*ratio r S x := by
  have ht : 1 ≤ (radius r S x : ℝ) := by exact_mod_cast (show 1 ≤ radius r S x from radius_pos hr hx)
  have hd : (radius r S x : ℝ) < (room r m S x + 1 : ℝ) * m := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp (Nat.lt_succ_self _)
  rw [ratio,ite_eq_right hx,max_eq_right ht,div_le_iff₀ (by positivity),
    ← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (zero_lt_one.trans_le ht)]
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  linarith only [mul_le_mul_of_nonneg_right hr' (zero_le_one.trans ht),
    mul_lt_mul_of_pos_left hd (zero_lt_one.trans_le hr')]


end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
