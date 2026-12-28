module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Exceptional

/-! # The finite weak estimate for mixed differences -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

open Finset

def pureCost (a c : Field) (n : ℕ) (s : Finset Node) :=
  (∑ w ∈ s, cost (smooth dx dx n a w)) + ∑ w ∈ s, cost (smooth dy dy n c w)

theorem pureCost_nonneg (a c : Field) (n : ℕ) (s : Finset Node) : 0 ≤ pureCost a c n s :=
  add_nonneg (sum_nonneg fun _ _ => cost_nonneg _) (sum_nonneg fun _ _ => cost_nonneg _)

theorem pureCost_zero_le (a c : Field) {r s : Finset Node} (hr : r ⊆ s) :
    pureCost a c 0 r ≤ 2 * ∑ w ∈ s, weight a c w := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hr
    (f := weight a c) (fun w _ _ => weight_nonneg _ _ w)) (by norm_num : (0 : ℝ) ≤ 2))
  rw [pureCost, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro w _
  rw [weight, mul_add]
  exact add_le_add (cost_le (a w)) (cost_le (c w))

theorem telescope (m a c : Field) (z : Node) (s : Finset Node)
    (ha : diff (dx 0) m = diff (dy 0) a)
    (hc : diff (dy 0) m = diff (dx 0) c)
    (hq : ∀ w ∈ s, SlopeGap m c w)
    (n l k : ℕ) (hk : l + 2*2^n ≤ k) (hs : square z (k+4*2^n) ⊆ s) :
    (∑ w ∈ square z l, score (smooth dx dy n m) (smooth dx dy n (exceptional a c s)) w) +
      392 * pureCost a c n (square z k) ≤ 784 * ∑ w ∈ s, weight a c w := by
  induction n generalizing l k with
  | zero =>
    have hz (w : Node) (hw : w ∈ square z l) :
        score (smooth dx dy 0 m) (smooth dx dy 0 (exceptional a c s)) w = 0 := by
      have hu : square w 2 ⊆ s := by
        rw [mem_square] at hw
        exact (square_le (by omega) (by omega) (by omega) (by omega)).trans hs
      exact terminal (hq w (hu (mem_square.mpr (by omega)))) hu
    rw [sum_eq_zero hz, zero_add]
    have h := pureCost_zero_le a c ((square_mono z (show k ≤ k+4*2^0 by omega)).trans hs)
    linarith only [h]
  | succ n ih =>
    rw [pow_succ] at hk hs
    have he := ih (l+4*2^n) (k+4*2^n) (by omega) ((square_mono z (by omega)).trans hs)
    have hstep := sum_step n _ _ _ (smooth dx dy n (exceptional a c s)) z
      (l := l) (k := k) (smooth_preserves_x ha n) (smooth_preserves_y hc n)
      (fun w hw => safe_or_covered a c s w n (by
        rw [mem_square] at hw
        exact (square_le (by omega) (by omega) (by omega) (by omega)).trans hs)) (by omega)
    have h₁ := sum_along_gap_le (smooth dx dx n a) z (dx n) (dy n)
      (m := k) (l := k+4*2^n) (small_dx n) (small_dy n) le_rfl
    have h₂ := sum_along_gap_le (smooth dy dy n c) z (dy n) (dx n)
      (m := k) (l := k+4*2^n) (small_dy n) (small_dx n) le_rfl
    unfold pureCost at he ⊢
    rw [smooth_xy, smooth_xy, smooth_x, smooth_y]
    linarith only [he, hstep, h₁, h₂]

theorem sum_smoothed_le (f : Field) (hf : ∀ w, 0 ≤ f w) (z : Node) (n l : ℕ) :
    (∑ w ∈ square z l, smooth dx dy n f w) ≤ ∑ w ∈ square z (l+4*2^n), f w := by
  have h (q : ℕ) : ∀ w, 0 ≤ smooth dx dy q f w := by
    induction q with
    | zero => exact hf
    | succ q hq => rw [smooth_xy]; exact blend_nonneg hq _ _
  induction n generalizing l with
  | zero =>
    exact sum_le_sum_of_subset_of_nonneg (square_mono z (Nat.le_add_right _ _))
      (fun w _ _ => hf w)
  | succ n ih =>
    rw [smooth_xy, pow_succ]
    refine (sum_blend_le _ (h n) z n (l := l+4*2^n) le_rfl).trans ?_
    rw [show l+4*(2^n*2) = l+4*2^n+4*2^n by omega]
    exact ih _

def mixed (f : Field) := diff (dx 0) (diff (dy 0) f)
def horiz (f : Field) := diff (dx 0) (diff (dx 0) f)
def vert (f : Field) := diff (dy 0) (diff (dy 0) f)

/-- A small mixed average together with the integer slope gap forces a
positive density of pure second differences. No smooth interpolation
or singular integral estimate is required. -/
theorem discrete_weak (f : Field) (z : Node) (n : ℕ)
    (hq : ∀ w ∈ square z (8*2^n), SlopeGap (mixed f) (vert f) w)
    (hf : ∀ w ∈ square z (8*2^n), |f w| ≤ ((2:ℝ)^n)^2 / 112) :
    ((2:ℝ)^n)^2 ≤ 2720 * ∑ w ∈ square z (8*2^n), weight (horiz f) (vert f) w := by
  let s := square z (8*2^n)
  let b := exceptional (horiz f) (vert f) s
  let M := smooth dx dy n (mixed f)
  let B := smooth dx dy n b
  have hn : 0 < (2:ℕ)^n := by positivity
  have hx : diff (dx 0) (mixed f) = diff (dy 0) (horiz f) := by
    unfold mixed horiz
    rw [diff_comm (dx 0) (dy 0) f, diff_comm (dx 0) (dy 0)]
  have hy : diff (dy 0) (mixed f) = diff (dx 0) (vert f) :=
    diff_comm _ _ _
  have ht := telescope _ _ _ z s hx hy hq n (2^n) (3*2^n) (by omega) (square_mono z (by omega))
  have hscore : ∑ w ∈ square z (2^n), score M B w ≤
      784 * ∑ w ∈ s, weight (horiz f) (vert f) w :=
    le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 392) (pureCost_nonneg _ _ _ _))) ht
  have hbad : ∑ w ∈ square z (2^n), B w ≤
      576 * ∑ w ∈ s, weight (horiz f) (vert f) w := by
    refine (sum_smoothed_le b (exceptional_nonneg _ _ _) z n _).trans ?_
    refine le_trans ?_ (exceptional_sum _ _ _)
    exact sum_le_sum_of_subset_of_nonneg (square_mono z (by omega))
      (fun w _ _ => exceptional_nonneg _ _ _ _)
  have hl : ∑ _w ∈ square z (2^n), (1/2 : ℝ) ≤ ∑ w ∈ square z (2^n), (score M B w + B w) := by
    refine sum_le_sum fun w hw => ?_
    have hm : |M w| ≤ 1/28 := by
      have hsum := smooth_mixed f w n (((2:ℝ)^n)^2 / 112) fun v hv =>
        hf v ((by
          rw [mem_square] at hw
          exact square_le (by omega) (by omega) (by omega) (by omega) :
            square w (4*2^n) ⊆ square z (8*2^n)) hv)
      apply le_of_mul_le_mul_left _ (show 0 < ((2:ℝ)^n)^2 by positivity)
      unfold M mixed
      linarith only [hsum]
    have hm' : (M w)^2 ≤ (1/28 : ℝ)^2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/28)]
      exact hm)
    have hh : 1 - 196 * (M w)^2 - B w ≤ score M B w := le_max_right _ _
    linarith only [hh, hm']
  rw [sum_const, nsmul_eq_mul, card_square, sum_add_distrib] at hl
  push_cast at hl
  linarith only [hl,hscore,hbad]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
