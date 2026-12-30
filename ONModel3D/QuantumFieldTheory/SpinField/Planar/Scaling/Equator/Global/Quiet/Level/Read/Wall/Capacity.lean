module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Spacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Across all walls the union of full cells meets a thin
neighbourhood of the pinned set. The cell volume removes three
powers of the mesh width from the resulting estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset StatisticalMechanics
open Window.Bridge (in_cube)
open Grid (labels filled filled_card)

variable {c : Site} {J P T : Finset Site} {m n R w : ℕ} {Q : ℝ}

def capacity (Q : ℝ) := (Q+1)*(2*4096)^2*514

theorem capacity_pos (hQ : 0 ≤ Q) : 0 < capacity Q := by unfold capacity; positivity

def patch (c : Site) (R n w : ℕ) (J : Finset Site) (i : ℕ) :=
  near c (level R w i) R n J

namespace Spacing

variable (s : Spacing R n w)
include s

private theorem size : reach R n + w ≤ 514*n*w := by
  have hn := s.levels
  have hs : R/(8*n) ≤ 512*n*w := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*n)
    exact (Nat.mul_div_le ..).trans (s.high.trans_eq (by ring))
  have h₁ : w ≤ n*w := Nat.le_mul_of_pos_left w hn
  have h₂ : 512*n*w = 512*(n*w) := Nat.mul_assoc ..
  have h₃ : 514*n*w = 514*(n*w) := Nat.mul_assoc ..
  unfold reach
  have := s.width
  omega

private theorem bound (hQ : 0 ≤ Q) :
    Q * ((2*R:ℕ):ℝ)^2 * ((reach R n + w:ℕ):ℝ) ≤
      ((n^2:ℕ):ℝ) * (capacity Q * (n:ℝ)^3) * (w:ℝ)^3 := by
  have he : (R:ℝ) ≤ 4096*(n:ℝ)^2*w := by exact_mod_cast s.high
  have hx : ((reach R n + w:ℕ):ℝ) ≤ 514*n*w := by exact_mod_cast s.size
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  have hp := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)
  refine (mul_le_mul (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (pow_le_pow_left₀ (by positivity) hp 2) (sq_nonneg _) (by positivity))
    hx (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  unfold capacity
  ring

theorem select (h : Band m c R J P T) (hs : Sparse J Q) :
    ∃ u : Fin (n^2) ↪ ℕ, ∀ i, u i < 2*n^2 ∧
      ((labels w (patch c R n w J (u i))).card : ℝ) ≤ capacity Q * (n:ℝ)^3 := by
  let F := fun i => filled w (patch c R n w J i)
  let D := range (2*n^2)
  have hp := s.width
  have hd : (D : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun z hi hj => ?_
    obtain ⟨x,hx,hx'⟩ := Grid.near hp hi
    obtain ⟨y,hy,hy'⟩ := Grid.near hp hj
    have he : (w:ℝ) ≤ 33*w := by linarith only [Nat.cast_nonneg (α := ℝ) w]
    exact hij (level_apart hp (near_inside hx) (near_inside hy) (hx'.trans he) (hy'.trans he))
  have hb (i) (hi : i ∈ D) : F i ⊆ move c (box (2*(2*R))) := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := Grid.near hp hx
    have hu := in_cube.mp (h.shell_inside (s.heights (mem_range.mp hi)) (near_inside hy))
    have hw : (2048:ℝ)*w ≤ R := by exact_mod_cast s.room
    rw [in_cube]
    push_cast at hu ⊢
    linarith only [hw,hd,hu,dist_triangle x y c,Nat.cast_nonneg (α := ℝ) w]
  have hl (i) (_ : i ∈ D) (x) (hx : x ∈ F i) : ∃ y ∈ J, dist x y ≤ ((reach R n + w:ℕ):ℝ) := by
    obtain ⟨z,hz,hd⟩ := Grid.near hp hx
    obtain ⟨y,hy,he⟩ := near_pin s.levels hz
    exact ⟨y,hy,(dist_triangle x z y).trans ((add_le_add hd he).trans_eq
      (by rw [Nat.cast_add,add_comm]))⟩
  have ht := hs.pack c (show 1 ≤ 2*R by have := h.pos; omega)
    (show 1 ≤ reach R n + w by omega) D F hd hb hl
  have hu := ht.trans (s.bound hs.thin.nonneg)
  dsimp only [F,D] at hu
  simp only [filled_card hp,Nat.cast_mul,Nat.cast_pow,← sum_mul] at hu
  refine select_half (n := n^2) (mul_pos (capacity_pos hs.thin.nonneg)
    (pow_pos (Nat.cast_pos.mpr s.levels) 3))
    (fun i => ((labels w (patch c R n w J i)).card : ℝ)) (fun _ => Nat.cast_nonneg _) ?_
  rw [Nat.cast_pow]
  exact le_of_mul_le_mul_right hu (by positivity : 0 < (w:ℝ)^3)

end Spacing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
