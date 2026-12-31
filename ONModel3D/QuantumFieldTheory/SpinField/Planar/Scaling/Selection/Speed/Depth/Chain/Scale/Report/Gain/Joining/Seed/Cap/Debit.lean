module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Root
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum one layer at a time while keeping the joint evaluation intact.
The two copies each contribute every scalar partition factor to the
same normalization. No factorization of the paired observables occurs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Shield.Frontier.Letter (Anchored)
open Real (exp)

inductive Debit (B : ℝ) : ℕ → ℝ → ℝ → ℝ → ℂ → Prop
  | stop {n : ℕ} {p z : ℝ} {x : ℂ} (h : ‖x‖ ≤ B*p*z) : Debit B n 0 p z x
  | next {I : Type} {S R : Finset I} {E : I → Finset I} {d : I → ℕ} {w : I → ℝ}
      {n : ℕ} {t r p z v c : ℝ} {x : ℂ} {y : Finset I → ℂ}
      (ha : Anchored S R E w d v (r*n)) (hw : ∀ i, 0 ≤ w i)
      (hc : 0 ≤ c) (hz : 0 ≤ z) (hp : 0 ≤ p) (ht : t ≤ 1)
      (he : x = (c:ℂ) * ∑ U ∈ S.powerset with Attached E R U, y U)
      (more : ∀ U ⊆ S, Attached E R U →
        Debit B (n + ∑ i ∈ U, d i) t (p * ∏ i ∈ U, w i) z (y U)) :
      Debit B n (r+t) p (c*z) x

namespace Debit

variable {B p z t : ℝ} {x : ℂ} {n : ℕ}

theorem bound (h : Debit B n t p z x) (hB : 0 ≤ B) :
    ‖x‖ ≤ B*p*z*exp (t*n) := by
  induction h with
  | stop h => simpa using h
  | @next I S R E d w n t r p z v c x y ha hw hc hz hp ht he _ ih =>
    let V := S.powerset.filter (Attached E R)
    have hu : (∑ U ∈ V, ‖y U‖) ≤ ∑ U ∈ V,
        (∏ i ∈ U, w i) * exp ((∑ i ∈ U, d i : ℕ) : ℝ) * (B*p*z*exp (t*n)) := by
      refine sum_le_sum fun U hU => ?_
      obtain ⟨hs,hf⟩ := mem_filter.mp hU
      refine (ih U (mem_powerset.mp hs) hf).trans ?_
      have hn : 0 ≤ ((∑ i ∈ U, d i : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Nat.cast_add,mul_add,Real.exp_add]
      have hw' : 0 ≤ ∏ i ∈ U, w i := prod_nonneg fun _ _ => hw _
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_left hn ht))
          (Real.exp_pos _).le) (by positivity)).trans_eq ?_
      ring
    rw [← sum_mul] at hu
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (hu.trans
      (mul_le_mul_of_nonneg_right (ha.price hw) (by positivity)))) hc).trans_eq ?_
    rw [add_mul,Real.exp_add]
    ring

end Debit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
