module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Panel
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Split a conditional posterior into inner and outer powers. All
identities are on the actual fibres of the observed record, including
when the observation is only a partial prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset hiding expect
open PowerSeries UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {X I : Type} [Fintype X] (p : Law X) (u : X → I)

def raw (E f : X → ℝ) (x : X) := Meet.Taylor.series (slice p u x)
  (fun y => E y.val) (fun y => f y.val)

def series (E f : X → ℝ) (x : X) := Meet.Taylor.response (slice p u x)
  (fun y => E y.val) (fun y => f y.val)

def response (n : ℕ) (E f : X → ℝ) (x : X) := coeff n (series p u E f x)

theorem response_zero (E f : X → ℝ) : response p u 0 E f = expect p u f :=
  funext fun _ => Meet.Taylor.zero _ _ _

theorem response_one (E f : X → ℝ) : response p u 1 E f = cov p u f E :=
  funext fun _ => Meet.Taylor.one _ _ _

theorem multiply (E f : X → ℝ) (x : X) :
    series p u E f x * raw p u E 1 x = raw p u E f x :=
  Meet.Taylor.multiply _ _ _

theorem raw_unit (E : X → ℝ) (x : X) : coeff 0 (raw p u E 1 x) = 1 :=
  Meet.Taylor.partition_unit _ _

theorem raw_coeff (E f : X → ℝ) (x : X) (n : ℕ) :
    coeff n (raw p u E f x) =
      (n.factorial:ℝ)⁻¹ * expect p u (fun y => f y * E y^n) x := by
  rw [raw,Meet.Taylor.series_coeff,expect,← Law.mean_const_mul]
  apply congrArg (slice p u x).mean
  funext y
  ring

private theorem binomial (n : ℕ) (a b : ℝ) :
    (a+b)^n / n.factorial =
      ∑ i ∈ range (n+1), ((i.factorial:ℝ)⁻¹*((n-i).factorial:ℝ)⁻¹)*(a^i*b^(n-i)) := by
  rw [add_pow,sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hi))]
  have h : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [mul_div_assoc,div_right_comm,div_self h,one_div,mul_inv_rev]
  ring

def error (A B f : X → ℝ) (x : X) :=
  raw p u (A+B) f x - raw p u A f x * raw p u B 1 x

theorem error_coeff (A B f : X → ℝ) (x : X) (n : ℕ) :
    coeff n (error p u A B f x) = ∑ i ∈ range (n+1),
      ((i.factorial:ℝ)⁻¹*((n-i).factorial:ℝ)⁻¹)*
        cov p u (fun y => f y*A y^i) (fun y => B y^(n-i)) x := by
  have he : coeff n (raw p u (A+B) f x) = ∑ i ∈ range (n+1),
      ((i.factorial:ℝ)⁻¹*((n-i).factorial:ℝ)⁻¹)*
        expect p u (fun y => (f y*A y^i)*B y^(n-i)) x := by
    rw [raw,Meet.Taylor.series_coeff]
    simp only [Pi.add_apply,binomial,mul_sum]
    rw [Law.mean_sum (slice p u x) (range (n+1)) (fun i (y : ↥(fibre u x)) => f y.val *
      (((i.factorial:ℝ)⁻¹*((n-i).factorial:ℝ)⁻¹)*(A y.val^i*B y.val^(n-i))))]
    refine sum_congr rfl fun i _ => ?_
    rw [expect,← Law.mean_const_mul]
    apply congrArg (slice p u x).mean
    funext y
    ring
  rw [error,map_sub,he,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [raw_coeff,Pi.one_apply,one_mul,cov]
  ring

theorem equation (A B f : X → ℝ) (x : X) :
    (series p u (A+B) f x - series p u A f x) * raw p u (A+B) 1 x =
      error p u A B f x - series p u A f x * error p u A B 1 x := by
  rw [sub_mul,multiply,error,error,mul_sub,← mul_assoc,multiply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
end
