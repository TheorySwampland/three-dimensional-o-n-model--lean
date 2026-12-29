module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Run
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The enlarged symmetric window includes the offset radial run.
Both outer prices and the first price beyond the original window
are paid by the added scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def centered (S : Finset Sweep.Site → ℝ) (r : ℝ) (k : ℕ) :=
  run S (r/2^k) (2*k+1)

theorem center_zero (S : Finset Sweep.Site → ℝ) (r : ℝ) :
    centered S r 0 = price S r := by
  simp [centered,run]

variable {S : Finset Sweep.Site → ℝ} {M r : ℝ}

private theorem price_mem (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hr : 0 < r) {i n : ℕ} (hi : i < n) : price S (r*2^i) ≤ run S r n :=
  Finset.single_le_sum (f := fun j => price S (r*2^j))
    (fun _ _ => price_nonneg hs he (by positivity)) (Finset.mem_range.mpr hi)

theorem cover (hs : StripEntropy S M) (he : ExteriorDecay S) (hr : 0 < r) (k m : ℕ) :
    let a := r/2^(k+1)
    let n := 2*k+m+2
    centered S r k ≤ run S a n ∧ price S (a/2^m) + price S (a*2^n/2^m) +
      price S (a*2^n) ≤ 3*(centered S r (k+m+1)-centered S r k) := by
  intro a n
  let x := a/2^m
  let y := r/2^k
  let z := y*2^(2*k+1)
  have hx : 0 < x := by unfold x a; positivity
  have hy : 0 < y := by unfold y; positivity
  have hz : 0 < z := by unfold z; positivity
  have hay : a * 2^1 = y := by unfold a y; rw [pow_succ]; field_simp
  have hxy : x * 2^(m+1) = y := by
    rw [← hay,pow_succ,pow_one,← mul_assoc]
    exact congrArg (· * 2) (div_mul_cancel₀ a (by positivity : (2:ℝ)^m ≠ 0))
  have hp : a*2^n/2^m = z := by
    rw [show n = 1+(2*k+1)+m by unfold n; omega,pow_add,← mul_assoc,
      mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^m ≠ 0),pow_add,← mul_assoc,hay]
  have hq : a*2^n = z*2^m := (div_eq_iff (by positivity : (2:ℝ)^m ≠ 0)).mp hp
  constructor
  · rw [show n = 1+(2*k+1)+m by unfold n; omega,run_add, run_add S a 1,hay]
    exact (le_add_of_nonneg_left (run_nonneg hs he (show 0 < a by unfold a; positivity) 1)).trans
      (le_add_of_nonneg_right (run_nonneg hs he (by unfold a; positivity) m))
  have hc : centered S r (k+m+1) = run S x (m+1) + centered S r k + run S z (m+1) := by
    have h0 : r/2^(k+m+1) = x := by
      unfold x a
      rw [show k+m+1 = k+1+m by omega,pow_add]
      field_simp
    unfold centered
    rw [h0,show 2*(k+m+1)+1 = (m+1)+(2*k+1)+(m+1) by omega,run_add,
      run_add S x (m+1),hxy,pow_add,← mul_assoc,hxy]
  have h₁ : price S x ≤ run S x (m+1) := by
    simpa only [pow_zero,mul_one] using price_mem hs he hx (Nat.zero_lt_succ m)
  have h₂ : price S z ≤ run S z (m+1) := by
    simpa only [pow_zero,mul_one] using price_mem hs he hz (Nat.zero_lt_succ m)
  have h₃ := price_mem hs he hz (Nat.lt_succ_self m)
  change price S x + _ + _ ≤ _
  rw [hp,hq,hc]
  linarith only [h₁,h₂,h₃,run_nonneg hs he hx (m+1),run_nonneg hs he hz (m+1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
