module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Exponential
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Statistic
import Mathlib.Tactic

/-! The unoriented edge count inherits the exponential bound by pairing
the two directed estimates. This completes strand.md (1) and (2). -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

open PhaseDiagram Arrow

private theorem exp_mean (x y : ℝ) :
    2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := by
  have h := sq_nonneg (Real.exp (x / 2) - Real.exp (y / 2))
  rw [sub_sq, sq, sq, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add,
    add_halves, add_halves, ← add_div] at h
  linarith

private theorem exp_pair (x y w A B : ℝ) :
    2 * Real.exp (w * (x + y)) ≤
      Real.exp ((B - A) / 2) * Real.exp (2 * w * x) +
      Real.exp ((A - B) / 2) * Real.exp (2 * w * y) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine le_trans (le_of_eq ?_) (exp_mean _ _)
  congr 2
  ring

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ}

theorem mgf_total (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (k : E) {w : ℝ} (hw : 0 ≤ w) :
    avg u v J t (fun m => Real.exp (w * total m k)) ≤
      Real.exp ((Real.exp (2 * w) - 1) * mean u v J t k / 2) := by
  let A (b : Bool) := (Real.exp (2 * w) - 1) * avg u v J t (fun m => m (k, b))
  let c (b : Bool) := Real.exp ((A (!b) - A b) / 2)
  have hn (b : Bool) := (moment_exp_arrow u v hJ t (k, b) (2 * w)).const_mul (c b)
  have h := avg_mono hJ ((moment_exp_total u v hJ t k w).const_mul 2)
    ((hn true).add (hn false)) (fun m => by
      simp only [total, XY.Current.count, Nat.cast_add]
      exact exp_pair _ _ _ (A true) (A false))
  rw [avg_const_mul, avg_add (hn true) (hn false), avg_const_mul, avg_const_mul] at h
  have hb (b : Bool) := mul_le_mul_of_nonneg_left
    (mgf_arrow hoff hJ t (k, b) (mul_nonneg zero_le_two hw)) (show 0 ≤ c b from (Real.exp_pos _).le)
  apply le_of_mul_le_mul_left _ zero_lt_two
  refine (h.trans (add_le_add (hb true) (hb false))).trans_eq ?_
  change c true * Real.exp (A true) + c false * Real.exp (A false) = _
  rw [avg_total u v hJ, mul_add, two_mul]
  unfold c
  rw [← Real.exp_add, ← Real.exp_add]
  change Real.exp ((A false - A true) / 2 + A true) +
      Real.exp ((A true - A false) / 2 + A false) =
    Real.exp ((A true + A false) / 2) + Real.exp ((A true + A false) / 2)
  congr 2 <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
