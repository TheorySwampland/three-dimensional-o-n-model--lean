module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Covariance
import Mathlib.Tactic.Positivity

/-! Dual tests on the output recover an absolute posterior mean. A
pointwise bound supplies each higher moment without changing its scale. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Prefix (collect values attained)
open scoped Classical

variable {X I J : Type} [Fintype X] {p q : Law X} {u : X → I} {v : X → J}
    {f g : X → ℝ} {k : ℕ} {M : ℝ}


open Meet.Taylor (logChange)

variable {B d : ℝ}

theorem mean_pull (p : Law X) (h : Sees u g) (f : X → ℝ) :
    p.mean (fun x => f x * g x) = p.mean (fun x => expect p u f x * g x) := by
  have he := expect_mean p u fun x => g x * f x
  rw [funext (expect_mul p h f)] at he
  simpa only [mul_comm (g _)] using he.symm

theorem dual_mean (p : Law X) (u : X → I) (f : X → ℝ)
    (h : ∀ g : X → ℝ, Sees u g → (∀ x, |g x| ≤ 1) → |p.mean (fun x => f x * g x)| ≤ M) :
    p.mean (fun x => |expect p u f x|) ≤ M := by
  let s (x : X) := if 0 ≤ expect p u f x then (1:ℝ) else -1
  have hs : Sees u s := by
    intro x y he
    simp only [s,sees_expect p u f he]
  have he (x : X) : |expect p u f x| = expect p u f x * s x := by
    unfold s
    by_cases h : 0 ≤ expect p u f x
    · rw [ite_eq_left h,abs_of_nonneg h,mul_one]
    rw [ite_eq_right h,abs_of_neg (lt_of_not_ge h),mul_neg_one]
  rw [funext he,← mean_pull p hs f]
  exact (le_abs_self _).trans (h s hs fun x => by unfold s; split <;> simp)

theorem Moment.of_scaled (hk : 0 < k) (hM : 0 ≤ M) (hd : 0 ≤ d) (hb : ∀ x, |f x| ≤ M)
    (h : p.mean (fun x => |f x|) ≤ M*d^k) : Moment p k (M*d) f := by
  refine ⟨mul_nonneg hM hd,?_⟩
  calc
    _ ≤ p.mean (fun x => M^(k-1) * |f x|) := by
      refine p.mean_mono fun x => ?_
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (hb x) (k-1)
      have he := mul_le_mul_of_nonneg_right hpow (abs_nonneg (f x))
      rwa [← pow_succ,Nat.sub_add_cancel hk] at he
    _ ≤ M^(k-1) * (M*d^k) := by
      rw [p.mean_const_mul]
      exact mul_le_mul_of_nonneg_left h (pow_nonneg hM _)
    _ = _ := by rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hk,mul_pow]

theorem cov_offset (p : Law X) (u : X → I) (f g : X → ℝ) {h : X → ℝ} (hh : Sees u h) :
    cov p u f g =
      expect p u (fun x => (f x - h x) * (g x - expect p u g x)) := by
  rw [← cov_center p u (fun x => f x - h x) g,cov_comm p u (fun x => f x - h x) g,
    cov_sub,cov_known p hh,cov_comm p u g f]
  simp

theorem expect_offset (p : Law X) (u : X → I) (f : X → ℝ) (h : Sees u g) :
    expect p u (fun y => f y - g y) = fun y => expect p u f y - g y := by
  funext x
  rw [expect_sub,expect_known p h]

omit [Fintype X] in
theorem Sees.trans {w : X → ℝ} (h : Sees u v) (hw : Sees v w) : Sees u w :=
  fun _ _ he => hw (h he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
