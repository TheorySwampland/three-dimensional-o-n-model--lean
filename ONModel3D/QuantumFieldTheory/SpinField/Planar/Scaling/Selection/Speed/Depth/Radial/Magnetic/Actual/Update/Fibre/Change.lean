module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A finite loss of moments controls the change of a normalized
posterior coefficient. The energy and test may both change. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset PowerSeries UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {X I : Type} [Fintype X] {p : Law X} {u : X → I}
    {n k : ℕ} {A B f g : X → ℝ} {M D ε : ℝ}

theorem change_power (hk : 0 < k) (hε : 0 ≤ ε)
    (ha : Moment p (2^(n+1)*k) M A) (hb : Moment p (2^(n+1)*k) M B)
    (hg : Moment p (2^(n+1)*k) D g) (hd : Moment p (2^(n+1)*k) (ε*M) (A-B))
    (he : Moment p (2^(n+1)*k) (ε*D) (f-g)) :
    Moment p k (4^n*ε*D*M^n) (fun x => f x*A x^n - g x*B x^n) := by
  induction n generalizing k with
  | zero =>
    rw [pow_one] at he
    simpa only [pow_zero,one_mul,mul_one] using! halve he
  | succ n ih =>
    have hM := ha.nonneg
    have hD := hg.nonneg
    rw [pow_succ,mul_assoc] at ha hb hg hd he
    have h₁ := ih (by omega : 0 < 2*k) ha hb hg hd he
    have h₃ : Moment p (2*k) M A := by simpa using weaken ha (Nat.zero_le (n+1))
    have h₄ : Moment p (2*k) (ε*M) (A-B) := by simpa using weaken hd (Nat.zero_le (n+1))
    have h₅ : Moment p (2*k) (D*M^n) (fun x => g x*B x^n) := by
      rw [pow_succ,mul_assoc] at hb hg
      exact product (show Moment p (2*(2*k)) D g by
        simpa using weaken hg (Nat.zero_le n)) (power hb)
    refine (((product h₁ h₃).add (product h₅ h₄) hk).mono ?_).dom ?_
    · rw [pow_succ,pow_succ]
      have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n))
        (by positivity : 0 ≤ ε*D*M^n*M)
      nlinarith only [h]
    intro x
    rw [Pi.sub_apply,pow_succ,pow_succ]
    exact le_of_eq (congrArg abs (by ring))

theorem change_raw (u : X → I) (hk : 0 < k) (hε : 0 ≤ ε)
    (ha : Moment p (2^(n+1)*k) M A) (hb : Moment p (2^(n+1)*k) M B)
    (hg : Moment p (2^(n+1)*k) D g) (hd : Moment p (2^(n+1)*k) (ε*M) (A-B))
    (he : Moment p (2^(n+1)*k) (ε*D) (f-g)) :
    Near p u u k n M D (4^n*ε) A B f g := by
  intro i hi
  have h := change_power hk hε (weaken ha (Nat.succ_le_succ hi))
    (weaken hb (Nat.succ_le_succ hi)) (weaken hg (Nat.succ_le_succ hi))
    (weaken hd (Nat.succ_le_succ hi)) (weaken he (Nat.succ_le_succ hi))
  have hM := ha.nonneg
  have hD := hg.nonneg
  refine (((h.post hk u).mono ?_).dom ?_)
  · gcongr
    norm_num
  intro x
  rw [raw_coeff,raw_coeff,← mul_sub,expect_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (i.factorial:ℝ)⁻¹)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _))

theorem change_bound (u : X → I) (hk : 0 < k) (hε : 0 ≤ ε)
    (ha : Moment p (2^(n+1)*(2^n*k)) M A) (hb : Moment p (2^(n+1)*(2^n*k)) M B)
    (hg : Moment p (2^(n+1)*(2^n*k)) D g) (hd : Moment p (2^(n+1)*(2^n*k)) (ε*M) (A-B))
    (he : Moment p (2^(n+1)*(2^n*k)) (ε*D) (f-g)) :
    Moment p k (loss n*(4^n*ε)*D*M^n)
      (fun x => response p u n A f x - response p u n B g x) := by
  have hz : Near p u u (2^n*k) n M 1 (4^n*ε) A B 1 1 :=
    change_raw u (by positivity) hε ha hb (Moment.uniform _ _ zero_le_one (by simp)) hd
      (Moment.uniform _ _ (by positivity) (by simp [hε]))
  rw [← mul_assoc,← pow_add] at ha hb hg
  exact continuity hk (by positivity) (weaken ha (Nat.le_add_right _ n))
    (weaken hb (Nat.le_add_right _ n)) (weaken hg (Nat.le_add_right _ n)) hz
    (change_raw u (by positivity) hε (by rw [← mul_assoc,← pow_add]; exact ha)
      (by rw [← mul_assoc,← pow_add]; exact hb) (by rw [← mul_assoc,← pow_add]; exact hg) hd he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
