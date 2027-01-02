module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds for a finite block of coefficients. A normalized constant term permits uniform division when the physical scale is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {d n i : ℕ} {w M : ℝ} {F G : PowerSeries ℝ}

theorem short {s : Finset ℕ} {g : ℕ → ℝ} (hs : s.card ≤ d+1)
    (hM : 0 ≤ M) (hg : ∀ i ∈ s, |g i| ≤ M) :
    |∑ i ∈ s, g i| ≤ length d * M := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hg).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (s.card:ℝ) ≤ (d:ℝ)+1) hM

theorem denominator (i : ℕ) (a : ℝ) : |a / i.factorial| ≤ |a| := by
  have h : 1 ≤ (i.factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  rw [abs_div,abs_of_nonneg (zero_le_one.trans h)]
  exact div_le_self (abs_nonneg _) h

theorem Sized.raise (h : Sized d w (cap d) F) (hw : 0 ≤ w) :
    Sized d w (limit d) F := fun i hi => (h i hi).trans
  (mul_le_mul_of_nonneg_right (cap_le _) (pow_nonneg hw _))

theorem Sized.evaluate (h : Sized d w (cap d) F) (hw : 0 ≤ w) :
    |read d F| ≤ limit d * max 1 (w^d) := by
  have hc : 0 ≤ cap d := zero_le_one.trans (cap_one _)
  rw [WordJet.read,limit,mul_assoc]
  refine short (by rw [card_range]) (mul_nonneg hc (le_max_of_le_left zero_le_one)) ?_
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  refine (h i hi').trans (mul_le_mul_of_nonneg_left ?_ hc)
  rcases le_total w 1 with hu|hu
  · exact le_max_of_le_left (pow_le_one₀ hw hu)
  exact le_max_of_le_right (pow_le_pow_right₀ hu hi')

theorem Sized.small (h : Sized d w (cap d) F) (hw : 0 ≤ w) (hu : w ≤ 1) :
    |read d F| ≤ limit d := by
  simpa only [max_eq_left (pow_le_one₀ hw hu : w^d ≤ 1),mul_one] using h.evaluate hw

theorem Sized.near (h : Sized d w (cap d) F) (hw : 0 ≤ w) (hu : w ≤ 1)
    (h₀ : coeff 0 F = 1) :
    |read d F - 1| ≤ limit d * w := by
  have hc : 0 ≤ cap d := zero_le_one.trans (cap_one _)
  rw [WordJet.read,sum_range_succ',h₀,add_sub_cancel_right,limit,mul_assoc]
  refine short (by rw [card_range]; omega) (mul_nonneg hc hw) ?_
  intro i hi
  refine (h _ (mem_range.mp hi)).trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact pow_le_of_le_one hw hu (Nat.succ_ne_zero _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
