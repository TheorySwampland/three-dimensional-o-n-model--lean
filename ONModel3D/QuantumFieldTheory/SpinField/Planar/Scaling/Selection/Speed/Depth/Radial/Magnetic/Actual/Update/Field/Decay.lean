module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Difference
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform bound on any fixed box, together with eventual
exponential comparison of consecutive panels, suffices to price the
whole family of layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field

open Finset MeasureTheory Reference
open Chain.Scale.Report.Gain.Carrier (Decays layer_size)
open Reverse (normAt normAt_nonneg normAt_sub normAt_lift)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {H : Layers A} {q : Letters A} {k : ℕ} {c D : ℝ}

theorem geometric (hc : 0 < c)
    (h : ∀ j, normAt q k (H j) ≤ D*exp (-(c*j))) :
    Decays q k (c/2) (D*(1-exp (-(c/2)))⁻¹) H := by
  have hr : exp (-(c/2)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hc))
  have hb (r : ℕ) : exp (c/2*(r:ℝ))*layer_size q k H r ≤ D*exp (-(c/2))^r := by
    refine (mul_le_mul_of_nonneg_left (h r) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add,← Real.exp_natCast_mul]
    congr 2
    ring
  have hs : Summable fun r : ℕ => D*exp (-(c/2))^r :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left D
  have hn (r : ℕ) : 0 ≤ exp (c/2*(r:ℝ))*layer_size q k H r :=
    mul_nonneg (Real.exp_pos _).le lpNorm_nonneg
  have hh := Summable.of_nonneg_of_le hn hb hs
  refine ⟨hh,(hh.tsum_le_tsum hb hs).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (Real.exp_pos _).le hr]

theorem decay (hc : 0 < c) (R : ℕ) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∃ D > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q : Letters A} {k : ℕ} {H : Layers A}, 0 < k →
        (∀ j, normAt q k (H j) ≤ w j) →
        (∀ j ≥ R, normAt q k (increment H (j+1)) ≤ exp (-(c*j))) →
        Decays q k (c/2) D (increment H) := by
  let v (j : ℕ) := (w (j+1)+w j)*exp (c*((j+1:ℕ):ℝ))
  have hv (j : ℕ) : 0 ≤ v j :=
    mul_nonneg (add_nonneg (hw _) (hw _)) (Real.exp_pos _).le
  let E := exp c + w 0 + ∑ j ∈ range R, v j
  have h₀ := hw 0
  have hs : 0 ≤ ∑ j ∈ range R, v j := sum_nonneg fun _ _ => hv _
  have hE : 0 < E := by unfold E; positivity
  have ht : 0 < 1-exp (-(c/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hc)))
  refine ⟨E*(1-exp (-(c/2)))⁻¹,by positivity,?_⟩
  intro A _ _ _ q k H hk hb h
  refine geometric hc fun j => ?_
  cases j with
  | zero =>
    rw [increment_zero,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,mul_one]
    exact (hb 0).trans ((le_add_of_nonneg_left (Real.exp_pos c).le).trans (le_add_of_nonneg_right hs))
  | succ j =>
    by_cases hj : R ≤ j
    · have he : exp c ≤ E := (le_add_of_nonneg_right h₀).trans (le_add_of_nonneg_right hs)
      refine (h j hj).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he
        (Real.exp_pos _).le))
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have he : v j ≤ E := (single_le_sum (f := v) (fun i _ => hv i)
      (mem_range.mpr (lt_of_not_ge hj))).trans (le_add_of_nonneg_left
        (add_nonneg (Real.exp_pos _).le h₀))
    rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),increment_succ]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) he
    refine (normAt_sub _ hk _ _).trans (add_le_add (hb _) ?_)
    rw [normAt_lift]
    exact hb _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field
end
