module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Any two positive dyadic schedules can be shifted by fixed nonnegative integers so both spacings lie in the appropriate factor-two ranges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric Filter
open Refined.Congruence (Test count)
open Refined.Dyadic (step Spaced)
open scoped Classical Topology

variable {s α b i o t t' a a' q m R R' : ℝ} {c : ℂ}
    {K K' : Finset (ℂ × ℝ)} {j k : ℕ}

theorem select (hq : 0 < q) (ht : q ≤ t) :
    ∃ n : ℕ, step t n ∈ Icc q (2*q) := by
  have he : ∃ n, step t n < 2*q :=
    (((Dyadic.tends (hq.trans_le ht)).mono_right nhdsWithin_le_nhds).eventually_lt_const
      (by positivity : 0 < 2*q)).exists
  refine ⟨Nat.find he,?_,(Nat.find_spec he).le⟩
  cases hn : Nat.find he with
  | zero => simpa only [step,pow_zero,div_one] using ht
  | succ n =>
    have h : 2*q ≤ step t n :=
      not_lt.mp (Nat.find_min he (by rw [hn]; exact Nat.lt_succ_self n))
    rw [Dyadic.half]
    linarith only [h]

theorem shifted (ht : step t j ∈ Icc q (2*q)) (n : ℕ) :
    step t (n+j) ∈ Icc (step q n) (2*step q n) := by
  have he : step t (n+j) = step t j/2^n := by rw [step,step,pow_add,mul_comm,div_div]
  rw [he,step]
  constructor
  · exact div_le_div_of_nonneg_right ht.1 (by positivity)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht.2 (by positivity)

theorem phase (hα : 0 < α) (ht : 0 < t) (ht' : 0 < t') :
    ∃ q : ℝ, 0 < q ∧ ∃ j k : ℕ, ∀ n : ℕ,
      step t (n+j) ∈ Icc (step q n) (2*step q n) ∧
      step t' (n+k) ∈ Icc (α*step q n) (2*(α*step q n)) := by
  let q := min t (t'/α)
  have hq : 0 < q := lt_min ht (div_pos ht' hα)
  obtain ⟨j,hj⟩ := select hq (show q ≤ t from min_le_left ..)
  obtain ⟨k,hk⟩ := select (mul_pos hα hq)
    ((le_div_iff₀' hα).mp (show q ≤ t'/α from min_le_right ..))
  refine ⟨q,hq,j,k,fun n => ⟨shifted hj n,?_⟩⟩
  rw [show α*step q n = step (α*q) n by rw [step,step,mul_div_assoc]]
  exact shifted hk n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
