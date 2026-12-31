module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-step estimate only needs to hold in a fixed small ball.
Half the target rate is reserved for the input from the trajectory
without letters. The induction stays in the same ball at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast

variable {E : Type*} [NormedAddCommGroup E] {P L K r δ t : ℝ} {B : ℕ → E} {D : ℕ → ℝ}

def charge (P L K r : ℝ) := P + 2*L*K/r

theorem below (hL : 0 ≤ L) (hK : 0 ≤ K) (hr : 0 < r) : P ≤ charge P L K r :=
  le_add_of_nonneg_right (by positivity)

theorem charge_nonneg (hP : 0 ≤ P) (hL : 0 ≤ L) (hK : 0 ≤ K) (hr : 0 < r) :
    0 ≤ charge P L K r := hP.trans (below hL hK hr)

theorem absorb (hP : 0 ≤ P) (hr : 0 < r) :
    r/2 * charge P L K r + L*K ≤ r * charge P L K r := by
  unfold charge
  field_simp
  linarith only [mul_nonneg hr.le hP]

theorem recurrence (hP : 0 ≤ P) (hL : 0 ≤ L) (hK : 0 ≤ K) (hr : 0 < r) (hu : r ≤ 1)
    (ht : 0 ≤ t) (hc : charge P L K r * t ≤ δ)
    (hB : ∀ j, ‖B j‖ ≤ K*t*r^j) (hi : D 0 ≤ P*t)
    (hs : ∀ j, D j ≤ δ → D (j+1) ≤ r/2 * D j + L*‖B j‖) (j : ℕ) :
    D j ≤ charge P L K r * t * r^j := by
  have hn := charge_nonneg hP hL hK hr
  induction j with
  | zero =>
    rw [pow_zero,mul_one]
    exact hi.trans (mul_le_mul_of_nonneg_right (below hL hK hr) ht)
  | succ j ih =>
    have hd := ih.trans ((mul_le_of_le_one_right (mul_nonneg hn ht)
      (pow_le_one₀ hr.le hu)).trans hc)
    calc
      _ ≤ r/2 * D j + L*‖B j‖ := hs j hd
      _ ≤ r/2 * (charge P L K r * t * r^j) + L*(K*t*r^j) :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
          (mul_le_mul_of_nonneg_left (hB j) hL)
      _ = (r/2 * charge P L K r + L*K) * (t*r^j) := by ring
      _ ≤ (r * charge P L K r) * (t*r^j) :=
        mul_le_mul_of_nonneg_right (absorb hP hr) (by positivity)
      _ = charge P L K r * t * r^(j+1) := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast
end
