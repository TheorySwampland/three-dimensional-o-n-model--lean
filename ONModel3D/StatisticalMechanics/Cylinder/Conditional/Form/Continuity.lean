module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Gradient
import Mathlib.Tactic

/-! Continuity and the elementary disintegration identities for the
quadratic and longitudinal readings, including configurations with
vanishing hidden coordinates. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

variable (d : T → T → ℝ) (w : T → ℝ)

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_value : Continuous (value (N := N) d w) := by
  unfold value axis
  fun_prop

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_sample (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => sample d w σ ε :=
  (continuous_value d w).comp (FixedCenter.Large.Sign.continuous_flip ε)

variable (β : ℝ) (p : Site →+ T) (h : ℝ)

theorem continuous_F : Continuous (F (N := N) d w β p h) :=
  Sign.continuous_expectation Sign.continuous_action (continuous_value d w)

theorem blind_F : Blind (0 : Fin N) (F d w β p h) :=
  Sign.blind_expectation _ _

theorem F_mean (σ : T → Spin N) :
    F d w β p h σ = mean (action β p h) σ (sample d w σ) := expectation_eq _ _ _

theorem residual_flip (σ : T → Spin N) (ε : T → ℤˣ) :
    residual d w β p h (flip 0 ε σ) = sample d w σ ε - F d w β p h σ := by
  rw [residual,blind_F d w β p h ε σ]
  rfl

theorem A_eq (σ : T → Spin N) (i : T) :
    A d w β p h σ i = axis σ i * C d w β p h σ i := by
  rw [A,expectation_eq,C,cov,← F_mean]
  simp_rw [residual_flip,axis_flip]
  simp only [mul_comm (bit i _) (axis σ i), ← mul_assoc, mul_right_comm _ (axis σ i),
    mean_right, sub_mul, mean_sub, mean_mul]
  ring

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_along (c : Fin N) (i : T) : Continuous (along d c i) := by
  unfold along
  fun_prop

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_total (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => total d w i σ ε :=
  (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_val j ε)).add continuous_const

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_rest (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => rest d w i σ ε :=
  (continuous_total d w i ε).sub (continuous_const.mul (continuous_val i ε))

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_cross (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => cross d w i σ ε :=
  continuous_const.mul (continuous_rest d w i ε)

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_reduced (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => reduced d w i σ ε :=
  (continuous_sample d w ε).sub
    (((continuous_apply i).comp Sign.continuous_axis).mul (continuous_cross d w i ε))

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_drift (c : Fin N) (i : T) (ε : T → ℤˣ) :
    Continuous fun σ => drift d w c i σ ε := by
  have ha := continuous_along d c i
  have ht := continuous_total (N := N) d w i ε
  unfold drift axis
  fun_prop

theorem continuous_direct (c : Fin N) (i : T) (ε : T → ℤˣ) :
    Continuous fun σ => direct d w β p h c i σ ε := by
  have ha := continuous_along d c i
  have hr := continuous_response (N := N) β p h i ε
  have ht := continuous_rest (N := N) d w i ε
  unfold direct
  fun_prop

theorem continuous_f (c : Fin N) (i : T) :
    Continuous (fun σ => f d w β p h c σ i) := by
  have hH : Continuous (action (N := N) β p h) := Sign.continuous_action
  exact (continuous_mean hH (continuous_direct d w β p h c i)).sub
    ((by fun_prop : Continuous fun σ : T → Spin N => (σ i).val c).mul
      ((continuous_cov hH (continuous_reduced d w i) (continuous_weight β p h i)).add
        (continuous_cov hH (continuous_cross d w i) (continuous_raw β p h i))))

theorem continuous_derivative (c : Fin N) (i : T) :
    Continuous fun σ => derivative d w β p h c σ i :=
  (continuous_mean Sign.continuous_action (continuous_drift d w c i)).add
    (continuous_cov Sign.continuous_action (continuous_sample d w) (continuous_score β p h c i))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
