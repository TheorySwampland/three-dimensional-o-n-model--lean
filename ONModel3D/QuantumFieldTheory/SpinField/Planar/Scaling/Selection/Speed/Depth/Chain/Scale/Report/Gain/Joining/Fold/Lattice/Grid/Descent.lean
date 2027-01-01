module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Grid.Telescope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Descend by one order using a coarse sample and the oscillation of the fine differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Grid

open Finset Real

variable {f : ℕ → ℝ} {m h n l k N : ℕ} {a b d ε : ℝ}


theorem oscillation (hb : 0 ≤ b) (he : 0 ≤ ε)
    (ht : ∀ j ≤ N, b*|fwdDiff 1 f j| ≤ ε) (hn : n ≤ N) :
    b*|f n - f 0| ≤ N*ε := by
  rw [show f n-f 0 = fwdDiff n f 0 by rw [fwdDiff,zero_add]]
  rw [telescope]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hb).trans ?_
  rw [mul_sum]
  apply (sum_le_sum (g := fun _ => ε) fun j hj => ht _ (by
    have := mem_range.mp hj
    omega)).trans
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) he

private theorem abs_triangle (x y : ℝ) : |x| ≤ |y| + |x-y| := by
  exact (show |x| = |y+(x-y)| by congr 1; ring).trans_le (abs_add_le _ _)

theorem step (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ a) (hm : m ≤ l)
    (hc : ∀ j ≤ l, |f (j*h)| ≤ d)
    (ht : ∀ j ≤ (l+1)*h, (h:ℝ)^(m+1)*|(fwdDiff 1)^[m+1] f j| ≤ a)
    (hn : n ≤ (l+1)*h) :
    (h:ℝ)^m * |(fwdDiff 1)^[m] f n| ≤ 2^l*d + 2*((l:ℝ)+1)*a := by
  let g := (fwdDiff 1)^[m] f
  have hl (j : ℕ) (hj : j ≤ (l+1)*h) :
      (h:ℝ)^m * |g j - g 0| ≤ (l+1:ℝ)*a := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hh : 0 < (h:ℝ))
    have h₁ := oscillation (f := g) (b := (h:ℝ)^(m+1)) (by positivity) ha
      (fun k hk => by simpa only [Function.iterate_succ_apply',g] using ht k hk) hj
    rw [pow_succ',mul_assoc,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h₁
    exact h₁.trans_eq (by ring)
  have hb : |(fwdDiff h)^[m] f 0 - (h:ℝ)^m*g 0| ≤ (l+1:ℝ)*a := by
    have hv : 0 < (h:ℝ)^m := by positivity
    refine (comparison (m := m) h 0 (f := f) (a := g 0)
      (ε := ((l+1:ℝ)*a)/((h:ℝ)^m)) fun j hj => ?_).trans_eq (mul_div_cancel₀ _ hv.ne')
    rw [le_div_iff₀ hv, mul_comm]
    rw [zero_add] at hj
    exact hl j (hj.trans (Nat.mul_le_mul_right h (hm.trans (Nat.le_succ l))))
  have h₁ := coarse (n := 0) (m := m) hc (by omega)
  rw [zero_mul] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm) hd)
  have h₃ : (h:ℝ)^m * |g 0| ≤ 2^l*d + ((l:ℝ)+1)*a := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (h:ℝ)^m), ← abs_mul]
    exact (abs_triangle _ _).trans (add_le_add h₂ (by rwa [abs_sub_comm]))
  refine (mul_le_mul_of_nonneg_left (abs_triangle (g n) (g 0))
    (by positivity : 0 ≤ (h:ℝ)^m)).trans ?_
  rw [mul_add]
  exact (add_le_add h₃ (hl n hn)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Grid
end
