module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Strip
import Mathlib.Tactic

/-! Reflection across the common gap proves logarithmic convexity
in the number of pairs, including at the empty run. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory Finset
open Periodic (T law)

theorem log_convex_pow {s : ℕ → ℝ} {a : ℕ} (hp : ∀ j ≤ a, 0 ≤ s j) (h0 : s 0 = 1)
    (hc : ∀ j, j+2 ≤ a → s (j+1)^2 ≤ s j * s (j+2)) :
    s 1 ^ a ≤ s a := by
  by_cases ha : a = 0
  · simp [ha,h0]
  have hstep (j : ℕ) (hj : j+1 ≤ a) : s 1 * s j ≤ s (j+1) := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rcases (hp (j+1) (by omega)).eq_or_lt with he | he
      · rw [← he,mul_zero]
        exact hp _ hj
      apply le_of_mul_le_mul_right _ he
      calc
        _ = s 1 * s (j+1)^2 := by ring
        _ ≤ s 1 * (s j * s (j+2)) := mul_le_mul_of_nonneg_left (hc j hj) (hp _ (by omega))
        _ = s 1 * s j * s (j+2) := by ring
        _ ≤ s (j+1) * s (j+2) :=
          mul_le_mul_of_nonneg_right (ih (by omega)) (hp _ hj)
        _ = _ := mul_comm _ _
  have hpow (j : ℕ) (hj : j ≤ a) : s 1 ^ j ≤ s j := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (hp 1 (by omega))).trans (hstep j hj)
  exact hpow a le_rfl

variable {N L : ℕ+} {n d a : ℕ} [NeZero n] {β : ℝ} {F : Row N L n → ℝ}

theorem run_nonneg (hβ : 0 ≤ β) (hL : Even L.val) (hF : Continuous F)
    (ha : 2*a*d ≤ L.val) : 0 ≤ run β F d (2*a) := by
  rw [two_mul,← pair_strip β hF]
  exact pair_nonneg hβ hL (by omega) (continuous_strip hF d a) (depends_strip F ha)

theorem run_convex (hβ : 0 ≤ β) (hL : Even L.val) (hF : Continuous F)
    (ha : 2*(a+2)*d ≤ L.val) :
    run β F d (2*(a+1)) ^ 2 ≤ run β F d (2*a) * run β F d (2*(a+2)) := by
  have ha' : 2*a*d ≤ L.val := (Nat.mul_le_mul_right d (by omega)).trans ha
  have h := pair_sq hβ hL (show d%2 ≤ 1 by omega)
    (continuous_strip hF d a) (continuous_strip hF d (a+2))
    (depends_strip F ha') (depends_strip F ha)
  rw [pair_strip β hF,pair_strip β hF,pair_strip β hF] at h
  rwa [show 2*(a+1) = a+2+a by omega,two_mul,two_mul]

theorem replicate (hβ : 0 ≤ β) (hL : Even L.val) (hF : Continuous F)
    (ha : 2*a*d ≤ L.val) :
    (∫ σ, F (row 0 σ) * F (row (d:ZMod L.val) σ) ∂law N L β n) ^ a ≤ run β F d (2*a) := by
  have hlo (b : ℕ) (hb : b ≤ a) : 2*b*d ≤ L.val :=
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hb)).trans ha
  have h := log_convex_pow (s := fun b => run β F d (2*b))
    (a := a) (fun b hb => run_nonneg hβ hL hF (hlo b hb)) (by simp [run])
    (fun j hj => run_convex hβ hL hF (hlo _ hj))
  have he : run β F d (2*1) =
      ∫ σ, F (row 0 σ) * F (row (d:ZMod L.val) σ) ∂law N L β n := by
    simp [run,Finset.prod_range_succ]
  rwa [he] at h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
