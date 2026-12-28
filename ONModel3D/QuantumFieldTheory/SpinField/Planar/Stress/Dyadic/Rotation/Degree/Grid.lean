module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Weak
public import Mathlib.Data.Nat.Log

/-! # The obstruction to a nearly constant mixed slope -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

open Finset

private theorem sum_line {H : ℕ} (hp : 0 < H) {L : ℝ} (F : ℕ → ℕ → ℝ)
    (h : ∀ j ∈ range (8*H), (H:ℝ) * (∑ i ∈ range (8*H), F j i) ≤ 4*L) :
    (∑ j ∈ range (8*H), ∑ i ∈ range (8*H), F j i) ≤ 32*L := by
  have hs := sum_le_sum h
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at hs
  push_cast at hs
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by exact_mod_cast hp)
  linarith only [hs]

theorem sum_weight {H : ℕ} (hp : 0 < H) (f : Field) {L : ℝ}
    (hf : ∀ x y, x ≤ 16*H → y ≤ 16*H → |f (x,y)| ≤ L)
    (hx : ∀ y ≤ 16*H, convexLine (fun x => f (x,y)) (16*H))
    (hy : ∀ x ≤ 16*H, convexLine (fun y => f (x,y)) (16*H)) :
    (∑ w ∈ square (H,H) (8*H), weight (horiz f) (vert f) w) ≤ 64*L := by
  unfold weight
  rw [sum_add_distrib, sum_square, sum_square, sum_comm]
  rw [show 64*L = 32*L+32*L by ring]
  apply add_le_add
  · refine sum_line hp (fun j i => |horiz f ((H,H)+(i,j))|) ?_
    intro j hj
    rw [mem_range] at hj
    have hr := line_cost (u := fun i => f (i,H+j)) (L := L) hp
      (fun i hi => hf i (H+j) hi (by omega)) (hx (H+j) (by omega))
    simpa only [horiz, diff, dx, pow_zero, Prod.mk_add_mk, add_zero,
      show ∀ k : ℕ, k+1+1=k+2 from fun _ => rfl] using hr
  · refine sum_line hp (fun i j => |vert f ((H,H)+(i,j))|) ?_
    intro i hi
    rw [mem_range] at hi
    have hr := line_cost (u := fun j => f (H+i,j)) (L := L) hp
      (fun j hj => hf (H+i) j (by omega) hj) (hy (H+i) (by omega))
    simpa only [vert, diff, dy, pow_zero, Prod.mk_add_mk, add_zero,
      show ∀ k : ℕ, k+1+1=k+2 from fun _ => rfl] using hr

private theorem small_order (f : Field) (hq : SlopeGap (mixed f) (vert f) (0,0))
    (hf : ∀ x y, x ≤ 1 → y ≤ 2 → |f (x,y)| ≤ 1/1000) : False := by
  have h (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
      |diff (dy 0) f (x,y)| ≤ 2/1000 := by
    refine (abs_sub _ _).trans ?_
    change |f (x,y+1)| + |f (x,y)| ≤ _
    linarith only [hf x (y+1) hx (by omega), hf x y hx (by omega)]
  have hm : |mixed f (0,0)| ≤ 4/1000 := by
    refine (abs_sub _ _).trans ?_
    change |diff (dy 0) f (1,0)| + |diff (dy 0) f (0,0)| ≤ _
    linarith only [h 1 0 (by decide) (by decide), h 0 0 (by decide) (by decide)]
  have hv (x : ℕ) (hx : x ≤ 1) : |vert f (x,0)| ≤ 4/1000 := by
    refine (abs_sub _ _).trans ?_
    change |diff (dy 0) f (x,1)| + |diff (dy 0) f (x,0)| ≤ _
    linarith only [h x 1 hx (by decide), h x 0 hx (by decide)]
  change 1/7 ≤ |mixed f (0,0)| + |vert f (0,0)| + |vert f (1,0)| at hq
  linarith only [hq, hm, hv 0 (by decide), hv 1 (by decide)]

/-- Separate convexity and a gap from the allowed mixed slopes rule out
uniform approximation of a bilinear function. -/
theorem grid_incompatible (f : Field) (j : ℕ) (hj : 1 ≤ j)
    (hf : ∀ x y, x ≤ j → y ≤ 2*j → |f (x,y)| ≤ (j:ℝ)^2/1000000000)
    (hx : ∀ y ≤ 2*j, convexLine (fun x => f (x,y)) j)
    (hy : ∀ x ≤ j, convexLine (fun y => f (x,y)) (2*j))
    (hq : ∀ x y, x+1 ≤ j → y+2 ≤ 2*j → SlopeGap (mixed f) (vert f) (x,y)) :
    False := by
  by_cases h : j < 16
  · refine small_order f (hq 0 0 (by omega) (by omega)) ?_
    intro x y hx' hy'
    refine (hf x y (by omega) (by omega)).trans ?_
    have he : (j:ℝ) < 16 := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  let n := Nat.log 2 (j/16)
  let H := 2^n
  have hp : 0 < H := by unfold H; positivity
  have hu : 16*H ≤ j := by
    have h₁ : H ≤ j/16 := Nat.pow_log_le_self _ (by omega)
    omega
  have hl : j < 32*H := by
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j/16)
    rw [pow_succ] at h₂
    change j/16 < H * 2 at h₂
    omega
  have hl' : (j:ℝ) < 32 * (H:ℝ) := by exact_mod_cast hl
  have he : (j:ℝ)^2/1000000000 ≤ (H:ℝ)^2/200000 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hb := sum_weight hp f (L := (H:ℝ)^2/200000)
    (fun x y xh yh => (hf x y (by omega) (by omega)).trans he)
    (fun y yh i ih => hx y (by omega) i (by omega))
    (fun x xh i ih => hy x (by omega) i (by omega))
  have ha := discrete_weak f (H,H) n
  have hg : ∀ w ∈ square (H,H) (8*H), SlopeGap (mixed f) (vert f) w := by
    rintro ⟨x,y⟩ hw
    rw [mem_square] at hw
    dsimp only at hw
    exact hq x y (by omega) (by omega)
  have hs : ∀ w ∈ square (H,H) (8*H), |f w| ≤ (H:ℝ)^2/112 := by
    rintro ⟨x,y⟩ hw
    rw [mem_square] at hw
    dsimp only at hw
    refine ((hf x y (by omega) (by omega)).trans he).trans ?_
    linarith only [sq_nonneg (H:ℝ)]
  have hc : (H:ℝ) = (2:ℝ)^n := by simp [H]
  rw [← hc] at ha
  have hp' : 0 < (H:ℝ) := by exact_mod_cast hp
  linarith only [ha hg hs, hb, sq_pos_of_pos hp']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
