module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Log
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local charge-two weights in `branch/range.md` and
`returnmark/transfer.md`. The latter takes its maximum over integer radii.
The dyadic maximum controls it using only axial monotonicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range

open Budget

/-- The smoothed axial amplitude at integer radius d. -/
def weight (b : ℕ → ℝ) (p : ℝ) (d : ℕ) : ℝ :=
  if hd : 0 < d then
    (Finset.Icc 1 d).sup' ⟨d, Finset.mem_Icc.mpr ⟨hd, le_rfl⟩⟩
      (fun l => ((l : ℝ) / d) ^ p * b l)
  else 0

/-- Time charged for a cell in the endpoint transfer. -/
def time (b : ℕ → ℝ) (p : ℝ) (d : ℕ) : ℝ := (d : ℝ)^3 * weight b p d

/-- The local amplitude in the row sum, with h = 2^j. -/
def dyadicWeight (b : ℕ → ℝ) (p : ℝ) (j : ℕ) : ℝ :=
  (Finset.Iic j).sup' ⟨j, Finset.mem_Iic.mpr le_rfl⟩
    (fun i => ((2 : ℝ)^i / 2^j)^p * b (2^i))

variable {b : ℕ → ℝ} {p A : ℝ} {d l i j : ℕ}

theorem weight_le_iff (hd : 0 < d) :
    weight b p d ≤ A ↔ ∀ l, 0 < l → l ≤ d → ((l : ℝ) / d)^p * b l ≤ A := by
  rw [weight, dite_eq_left hd]
  erw [Finset.sup'_le_iff]
  simp only [Finset.mem_Icc, and_imp, Nat.lt_iff_add_one_le, zero_add]

theorem le_weight (b : ℕ → ℝ) (p : ℝ) (hl : 0 < l) (hd : l ≤ d) :
    ((l : ℝ) / d)^p * b l ≤ weight b p d :=
  (weight_le_iff (hl.trans_le hd)).mp le_rfl l hl hd

theorem self_le_weight (b : ℕ → ℝ) (p : ℝ) (hd : 0 < d) : b d ≤ weight b p d := by
  simpa only [div_self (by positivity : (d : ℝ) ≠ 0), Real.one_rpow, one_mul] using
    le_weight b p hd le_rfl

theorem le_dyadicWeight (b : ℕ → ℝ) (p : ℝ) (hij : i ≤ j) :
    ((2 : ℝ)^i / 2^j)^p * b (2^i) ≤ dyadicWeight b p j :=
  Finset.le_sup' (fun t => ((2 : ℝ)^t / 2^j)^p * b (2^t)) (Finset.mem_Iic.mpr hij)

theorem self_le_dyadicWeight (b : ℕ → ℝ) (p : ℝ) (j : ℕ) :
    b (2^j) ≤ dyadicWeight b p j := by
  simpa only [div_self (by positivity : (2 : ℝ)^j ≠ 0), Real.one_rpow, one_mul] using
    le_dyadicWeight b p (le_refl j)

/-- Passing to a smaller dyadic length increases the envelope by at most
the inverse p-th power of the scale ratio. -/
theorem dyadicWeight_scale (b : ℕ → ℝ) (p : ℝ) (hij : i ≤ j) :
    dyadicWeight b p i ≤ ((2 : ℝ)^j / 2^i)^p * dyadicWeight b p j := by
  apply Finset.sup'_le
  intro t ht
  have h := mul_le_mul_of_nonneg_left
    (le_dyadicWeight b p ((Finset.mem_Iic.mp ht).trans hij))
    (show 0 ≤ ((2 : ℝ)^j / 2^i)^p by positivity)
  rwa [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    mul_comm ((2 : ℝ)^j / 2^i), div_mul_div_cancel₀ (by positivity)] at h

theorem dyadicWeight_le_weight (b : ℕ → ℝ) (p : ℝ) (j : ℕ) :
    dyadicWeight b p j ≤ weight b p (2^j) := by
  apply Finset.sup'_le
  intro t ht
  simpa only [Nat.cast_pow, Nat.cast_two] using
    le_weight b p (by positivity : 0 < 2^t)
      (Nat.pow_le_pow_right (by decide) (Finset.mem_Iic.mp ht : t ≤ j))

theorem weight_le_dyadicWeight (hb : ∀ n, 0 < b n) (hm : Antitone b) (hp : 0 ≤ p)
    (j : ℕ) : weight b p (2^j) ≤ (2 : ℝ)^p * dyadicWeight b p j := by
  refine (weight_le_iff (by positivity)).mpr fun l hl hlj => ?_
  let t := Nat.log 2 l
  have ht : 2^t ≤ l := Nat.pow_log_le_self _ hl.ne'
  have htj : t ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (ht.trans hlj)
  have hu : (l : ℝ) ≤ 2 * (2 : ℝ)^t := by
    have h : l ≤ 2 * 2^t := by
      rw [mul_comm, ← pow_succ]
      exact (Nat.lt_pow_succ_log_self (by decide) l).le
    exact_mod_cast h
  rw [Nat.cast_pow, Nat.cast_two]
  calc
    _ ≤ (2 * (2 : ℝ)^t / 2^j)^p * b (2^t) :=
      mul_le_mul (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right hu (by positivity)) hp) (hm ht) (hb l).le (by positivity)
    _ = (2 : ℝ)^p * (((2 : ℝ)^t / 2^j)^p * b (2^t)) := by
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_dyadicWeight b p htj) (by positivity)

theorem log_dyadic_term (hb : ∀ n, 0 < b n) (p : ℝ) (i j : ℕ) :
    Real.logb 2 (((2 : ℝ)^i / 2^j)^p * b (2^i)) =
      p * ((i : ℝ) - j) + dyadicLog b i := by
  rw [Real.logb_mul (by positivity) (hb _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div (by positivity) (by positivity), logb_two_pow, logb_two_pow]
  rfl

/-- The maximizing radius carries its own full-history qualification.
No qualification of the requested inner radius 2^j is imposed. -/
theorem dyadicWeight_witness (hb : ∀ n, 0 < b n) (p : ℝ) (j : ℕ) :
    ∃ i ≤ j, IsRecord (dyadicLog b) (-p) i ∧
      dyadicWeight b p j = ((2 : ℝ)^i / 2^j)^p * b (2^i) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.Iic j) ⟨j, Finset.mem_Iic.mpr le_rfl⟩
    (fun t => ((2 : ℝ)^t / 2^j)^p * b (2^t))
  have hij := Finset.mem_Iic.mp hi
  change dyadicWeight b p j = _ at he
  refine ⟨i, hij, ?_, he⟩
  intro t ht
  have h := (le_dyadicWeight b p (ht.trans hij)).trans_eq he
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (by positivity) (hb _)) h
  rw [log_dyadic_term hb, log_dyadic_term hb] at hl
  linarith only [hl]

theorem dyadicWeight_of_record (hb : ∀ n, 0 < b n)
    (h : IsRecord (dyadicLog b) (-p) j) : dyadicWeight b p j = b (2^j) := by
  refine le_antisymm ?_ (self_le_dyadicWeight ..)
  apply Finset.sup'_le
  intro i hi
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (mul_pos (by positivity) (hb _)) (hb _)).mp
  rw [log_dyadic_term hb]
  change _ ≤ dyadicLog b j
  linarith only [h i (Finset.mem_Iic.mp hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range
end
