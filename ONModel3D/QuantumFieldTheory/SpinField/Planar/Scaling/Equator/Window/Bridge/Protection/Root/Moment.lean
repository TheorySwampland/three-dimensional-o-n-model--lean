module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Primitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two local color moments at one site. Removing one selected
half-edge leaves a single integral in the squared radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory Colour
open scoped ENNReal

theorem nonneg {q : ℝ} (hq : 0 ≤ q) (a b : ℕ) : 0 ≤ M q a b := by
  unfold M
  split <;> positivity

theorem continuous (a b : ℕ) : Continuous fun q => M q a b := by
  unfold M
  split <;> fun_prop

theorem exchange (q : ℝ) (a b : ℕ) : M q a b = M q b a := by
  unfold M
  simp only [and_comm,add_comm a b,mul_comm (Nat.doubleFactorial (a-1) : ℝ)]

theorem integrated (q : ℝ) (a b : ℕ) :
    (∫ t in (0:ℝ)..q, M t a b) = q * M q a b / (↑((a+b)/2 : ℕ) + 1) := by
  by_cases he : Even a ∧ Even b
  · simp only [M,he,true_and,ite_true]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
      integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,pow_succ]
    ring
  simp [M,he]

theorem second (q : ℝ) (a b : ℕ) :
    M q (a+2) b = ((a:ℝ)+1)/2 * ∫ t in (0:ℝ)..q, M t a b := by
  have hp : Even (a+2) ↔ Even a := by simp [Nat.even_iff]
  rw [integrated]
  by_cases he : Even a ∧ Even b
  · simp only [M,hp,he,true_and,ite_true,show a+2-1 = a+1 by omega,
      show (a+2+b)/2 = (a+b)/2+1 by omega,Nat.doubleFactorial_add_one,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  simp [M,hp,he]

theorem extra (q : ℝ) (a b : ℕ) :
    M q (a+1) b = (a:ℝ)/2 * ∫ t in (0:ℝ)..q, M t (a-1) b := by
  cases a with
  | zero => simp [M]
  | succ a =>
    rw [Nat.succ_sub_one,Nat.cast_succ]
    exact second q a b

theorem sum_second (q : ℝ) (a b : ℕ) :
    M q (a+2) b + M q (b+2) a = q * M q a b := by
  rw [second,second,integrated,integrated,exchange q b a,add_comm b a]
  by_cases he : Even a ∧ Even b
  · have ha : a % 2 = 0 := Nat.even_iff.mp he.1
    have hb : b % 2 = 0 := Nat.even_iff.mp he.2
    have hh : 2 * (↑((a+b)/2 : ℕ) : ℝ) = a+b := by exact_mod_cast
      (show 2*((a+b)/2) = a+b by omega)
    field_simp
    linear_combination -q * M q a b * hh
  simp [M,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
