module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Assign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose twice as many walls as needed. Their spacing leaves
room for the large cubes from any two different walls, including
the cubes used only for comparison with the local free laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset StatisticalMechanics
open Window.Bridge (in_cube)

variable {c x y z : Site} {J P T : Finset Site} {m n R w i j : ℕ}

structure Spacing (R n w : ℕ) : Prop where
  levels : 1 ≤ n
  width : 1 ≤ w
  low : 2048*n^2*w ≤ R
  high : R ≤ 4096*n^2*w

theorem spacing (hn : 0 < n) (hr : 2048*n^2 ≤ R) : ∃ w, Spacing R n w := by
  let w := R/(2048*n^2)
  have hw : 1 ≤ w := (Nat.le_div_iff_mul_le (by positivity : 0 < 2048*n^2)).mpr
    (by rw [one_mul]; exact hr)
  refine ⟨w,hn,hw,Nat.mul_div_le ..,?_⟩
  have h : R < (2048*n^2)*(w+1) := Nat.lt_mul_div_succ _ (by positivity : 0 < 2048*n^2)
  exact h.le.trans ((Nat.mul_le_mul_left _ (by omega : w+1 ≤ 2*w)).trans_eq (by ring))

def level (R w i : ℕ) := R+R/4+128*w*i

theorem level_spread (h : i < j) : level R w i + 128*w ≤ level R w j := by
  have hh := Nat.mul_le_mul_left (128*w) (show i+1 ≤ j from h)
  rw [Nat.mul_succ] at hh
  unfold level
  omega

theorem level_apart (hw : 0 < w) (hx : x ∈ shell c (level R w i))
    (hy : y ∈ shell c (level R w j)) (hx' : dist z x ≤ 33*(w:ℝ))
    (hy' : dist z y ≤ 33*(w:ℝ)) : i = j := by
  have hm : dist x c ≤ 33*(w:ℝ) + (33*(w:ℝ)+dist y c) := by
    rw [dist_comm z x] at hx'
    exact (dist_triangle x z c).trans (add_le_add hx'
      ((dist_triangle z y c).trans (add_le_add hy' le_rfl)))
  have hn : dist y c ≤ 33*(w:ℝ) + (33*(w:ℝ)+dist x c) := by
    rw [dist_comm z y] at hy'
    exact (dist_triangle y z c).trans (add_le_add hy'
      ((dist_triangle z x c).trans (add_le_add hx' le_rfl)))
  rw [shell_dist hx,shell_dist hy] at hm hn
  have hp : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  rcases lt_trichotomy i j with h|h|h
  · have h₀ : (level R w i:ℝ) + 128*w ≤ level R w j := by exact_mod_cast level_spread (w := w) (R := R) h
    linarith only [h₀,hn,hp]
  · exact h
  have h₀ : (level R w j:ℝ) + 128*w ≤ level R w i := by exact_mod_cast level_spread (w := w) (R := R) h
  linarith only [h₀,hm,hp]

namespace Spacing

variable (s : Spacing R n w)
include s

theorem room : 2048*w ≤ R := by
  have he := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2048 (one_le_pow₀ s.levels (n := 2)))
  rw [mul_one] at he
  exact he.trans s.low

theorem positive : 0 < R := lt_of_lt_of_le (by have := s.width; omega) s.room

theorem heights (hi : i < 2*n^2) : Heights R (level R w i) := by
  refine ⟨Nat.le_add_right ..,?_⟩
  have h : 8*(128*w*i) ≤ R := by
    refine le_trans ?_ s.low
    exact (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (128*w) hi.le)).trans_eq (by ring)
  unfold level
  omega

theorem ready (h : Band m c R J P T) (hi : i < 2*n^2) :
    Grid.Ready m w P (near c (level R w i) R n J) := by
  have hm : (2048:ℝ)*w ≤ R := by exact_mod_cast s.room
  refine ⟨s.width,fun x hx z hz => h.room (in_cube.mpr ?_),fun x hx y hy => ?_⟩
  · have hu := in_cube.mp (h.shell_inside (s.heights hi) (near_inside hx))
    have hv := in_cube.mp hz
    push_cast at hu hv ⊢
    linarith only [hu,hv,dist_triangle z x c,hm,Nat.cast_nonneg (α := ℝ) w]
  have hv := h.shell_gap (s.heights hi) (near_inside hx) hy
  linarith only [hm,hv,Nat.cast_nonneg (α := ℝ) w]

end Spacing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
