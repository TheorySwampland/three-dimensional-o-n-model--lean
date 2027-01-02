module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Channel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded two-sided orbit of a self-adjoint step is two-periodic. Positivity removes the alternating component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open scoped InnerProductSpace

theorem convex_bound (a : ℤ → ℝ) (k : ℤ) (hb : ∃ C, ∀ n, a n ≤ C)
    (h : ∀ n, 2*a (n+k) ≤ a n + a (n+k+k)) (n : ℤ) : a (n+k) ≤ a n := by
  obtain ⟨C,hC⟩ := hb
  let d := a (n+k) - a n
  have hi (j : ℕ) :
      d ≤ a (n+j*k+k) - a (n+j*k) ∧ a n + j*d ≤ a (n+j*k) := by
    induction j with
    | zero =>
      simp [d]
    | succ j ih =>
      have he : n+((j+1:ℕ):ℤ)*k = n+j*k+k := by push_cast; ring
      rw [he,Nat.cast_succ]
      exact ⟨by linarith only [ih.1,h (n+j*k)],by linarith only [ih.1,ih.2]⟩
  by_contra! ht
  have hd : 0 < d := sub_pos.mpr ht
  obtain ⟨j,hj⟩ := exists_nat_gt ((C-a n)/d)
  linarith only [(div_lt_iff₀ hd).mp hj,(hi j).2,hC (n+j*k)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {t : H →L[ℝ] H}

theorem periodic (h : ∀ x y, ⟪t x,y⟫_ℝ = ⟪x,t y⟫_ℝ) (k : ℤ) (U : ℤ → H)
    (hb : ∃ C, ∀ n, ‖U n‖ ≤ C) (hu : ∀ n, U n = t (U (n+k))) :
    ∀ n, t (t (U n)) = U n := by
  let a (n : ℤ) := ‖U n‖^2
  have ha : ∃ C, ∀ n, a n ≤ C := by
    obtain ⟨C,hC⟩ := hb
    exact ⟨C^2,fun n => pow_le_pow_left₀ (norm_nonneg _) (hC n) 2⟩
  have he (n : ℤ) : ‖U n - U (n+k+k)‖^2 = a n - 2*a (n+k) + a (n+k+k) := by
    have hi : ⟪U n,U (n+k+k)⟫_ℝ = a (n+k) := by
      rw [hu n,h,← hu (n+k),real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real,hi]
  have hc (n : ℤ) : 2*a (n+k) ≤ a n + a (n+k+k) := by
    linarith only [he n,sq_nonneg ‖U n - U (n+k+k)‖]
  have hs (n : ℤ) : a (n+k) = a n := by
    have hc' (j : ℤ) : 2*a (j+ -k) ≤ a j + a (j+ -k+ -k) := by
      have hh := hc (j+ -k+ -k)
      rw [show j+ -k+ -k+k = j+ -k by omega,show j+ -k+k = j by omega] at hh
      rwa [add_comm (a j)]
    have hi := convex_bound a (-k) ha hc' (n+k)
    rw [add_neg_cancel_right] at hi
    exact le_antisymm (convex_bound a k ha hc n) hi
  have hf (n : ℤ) : U n = U (n+k+k) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact sq_eq_zero_iff.mp (by rw [he,hs (n+k),hs n]; ring)
  intro n
  calc
    t (t (U n)) = t (t (U (n+k+k))) := by rw [← hf n]
    _ = U n := by rw [← hu (n+k),← hu n]

theorem fixed (h : ∀ x y, ⟪t x,y⟫_ℝ = ⟪x,t y⟫_ℝ) (hp : ∀ x, 0 ≤ ⟪x,t x⟫_ℝ)
    (k : ℤ) (U : ℤ → H) (hb : ∃ C, ∀ n, ‖U n‖ ≤ C) (hu : ∀ n, U n = t (U (n+k))) :
    ∀ n, t (U n) = U n := by
  intro n
  have ht : t (t (U n)-U n) = -(t (U n)-U n) := by
    rw [map_sub,periodic h k U hb hu n,neg_sub]
  have hi := hp (t (U n)-U n)
  rw [ht,inner_neg_right] at hi
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm
    (neg_nonneg.mp hi) real_inner_self_nonneg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
