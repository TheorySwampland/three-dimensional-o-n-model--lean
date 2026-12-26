module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On the truncated law the radial cost of the central angle has a
quadratic bound in the displacement of the noisy leaf from one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open Four.Stream
open Leaf (Side)

private theorem quadratic (z : ℂ) : 2 * (‖z‖ - z.re) ≤ ‖z - 1‖^2 := by
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith only [h, sq_nonneg (‖z‖ - 1)]

private theorem score_arith {s C δ : ℝ} {z : ℂ} (hs : 0 < s) (hd : ‖z-1‖ ≤ δ)
    (h₁ : ‖z‖/s - 1 ≤ C) (h₂ : C ≤ ‖z‖/s) :
    |z.re/s - C| ≤ 1 + δ^2/(2*s) := by
  have h₃ : ‖z‖/s - z.re/s ≤ δ^2/(2*s) := by
    rw [← sub_div, div_le_div_iff₀ hs (by positivity), ← mul_assoc, mul_comm _ 2]
    exact mul_le_mul_of_nonneg_right
      ((quadratic z).trans (pow_le_pow_left₀ (norm_nonneg _) hd 2)) hs.le
  refine abs_le.mpr ⟨by linarith,?_⟩
  linarith only [h₁, div_le_div_of_nonneg_right (Complex.re_le_norm z) hs.le,
    show 0 ≤ δ^2/(2*s) by positivity]

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph N V E) {ω : Snapshot N V E} {s K R : ℝ}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem leaf_distance (hs : 0 < s) (hq : Flow.Bounded K ω.1)
    (hx : ∀ j, |ω.2 j| ≤ R) (i : Side E) :
    ‖G.Z ω.1 s ω.2 (i,true) - 1‖ ≤ s*K + 2*R := by
  have h₁ : ‖(s:ℂ) * G.drift ω.1 (i,true)‖ ≤ s*K := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (hq.amp G true i) hs.le
  have h₂ : ‖point ω.2 (i,true)‖ ≤ R+R :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hx _) (hx _))
  rw [Graph.Z, add_assoc, add_sub_cancel_left, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem signal_false_bound (hs : 0 < s) (hq : Flow.Bounded K ω.1)
    (hx : ∀ j, |ω.2 j| ≤ R)
    (ht : ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    |signal G s false ω i| ≤ 1 + (s*K+2*R)^2/(2*s) := by
  rw [signal_false, central_eq]
  have hT := pos_of_box G ht
  exact score_arith hs (leaf_distance G hs hq hx i)
    (Leaf.C_zero_ge _ _ (amp_nonneg G _) hs hT i)
    (Leaf.C_zero_le _ _ (amp_nonneg G _) hs hT.nonneg i)

theorem signal_true_bound (hs : 0 < s) (hK : 0 ≤ K) (hq : Flow.Bounded K ω.1)
    (ht : ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    |signal G s true ω i| ≤ 4*K := by
  rw [signal, amp_record]
  have hT := pos_of_box G ht
  refine (Shift.signal_bound _ _ (amp_nonneg G ω.1) hs hT true _ i).trans ?_
  change 2 * (G.amp ω.1 true i * G.T ω.1 s ω.2 true i) ≤ _
  linarith only [mul_le_mul (hq.amp G true i) (ht i).2 (hT i).le hK]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end
