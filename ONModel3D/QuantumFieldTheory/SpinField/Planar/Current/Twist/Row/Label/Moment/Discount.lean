module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Pad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The protected-pair lower bound with a factor of eight between
the chosen ordinary unit and a retained two-point response. The
finite-volume comparison may cost a factor of two on either side of
the dyadic interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian
open NonGaussian.Relative.Weak (State pad add_dipole small small_pos small_le)

variable {U : ℝ} {J : State} {X : List Site} {f : Site → Site} {k m : ℕ}

def threshold (m : ℕ) := small m / 4^m

theorem threshold_pos (m : ℕ) : 0 < threshold m := div_pos (small_pos _) (by positivity)

theorem threshold_le (h : k < m) :
    (k:ℝ) * k.factorial * threshold m ≤ 1 / 16^(k+1) := by
  rw [threshold,← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (small_le h) (by positivity : 0 ≤ (4:ℝ)^m)).trans ?_
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [show (16:ℝ) = 4*4 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)

theorem discount (hU : 0 < U) (hn : X.Nodup) (hm : X.length ≤ m)
    (hd : ∀ x ∈ X, U/8 ≤ J.pair x (f x))
    (hp : ∀ x ∈ X, ∀ y ∈ X, J.pair x (f y) ≤ U)
    (hq : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → J.pair x y ≤ U)
    (hc : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → J.pair (f x) (f y) ≤ threshold m * U) :
    (U/16)^X.length ≤ J.read (pad f X) := by
  induction X with
  | nil => simp [pad,J.one]
  | cons x X ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have hi (z) (hz : z ∈ X) := List.mem_cons_of_mem x hz
    have he (z) (hz : z ∈ X) : x ≠ z := fun h => hx (h.symm ▸ hz)
    rw [List.length_cons] at hm ⊢
    have hh := ih hn (by omega) (fun z hz => hd _ (hi z hz))
      (fun z hz y hy => hp _ (hi z hz) _ (hi y hy))
      (fun z hz y hy => hq _ (hi z hz) _ (hi y hy))
      (fun z hz y hy => hc _ (hi z hz) _ (hi y hy))
    have hl := mul_le_mul hh (hd x List.mem_cons_self) (by positivity) (J.nonneg _)
    have hg := add_dipole (J := J) (f := f) (x := x) hU.le
      (fun z hz y hy => hp _ (hi z hz) _ (hi y hy))
      (fun z hz => hc _ List.mem_cons_self _ (hi z hz) (he _ hz))
      (fun z hz => hq _ (hi z hz) _ List.mem_cons_self (he _ hz).symm)
    have ha : X.length * (X.length.factorial * U^X.length * (threshold m*U)) ≤
        (U/16)^(X.length+1) := by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
        (threshold_le hm) (pow_pos hU (X.length+1)).le).trans_eq ?_)
      · rw [pow_succ U]; ring
      rw [div_pow]
      ring
    rw [pow_succ (U/16)] at ha ⊢
    linarith only [hl,hg,ha]

theorem discount_price (hU : 0 < U) (hn : X.Nodup) (hm : X.length ≤ m)
    (hd : ∀ x ∈ X, U/8 ≤ J.pair x (f x))
    (hp : ∀ x ∈ X, ∀ y ∈ X, J.pair x (f y) ≤ U)
    (hq : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → J.pair x y ≤ U)
    (hc : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → J.pair (f x) (f y) ≤ threshold m * U) :
    U^X.length ≤ (16:ℝ)^m * J.read (pad f X) := by
  have hh := discount hU hn hm hd hp hq hc
  rw [div_pow,div_le_iff₀' (by positivity)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hm) (J.nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
