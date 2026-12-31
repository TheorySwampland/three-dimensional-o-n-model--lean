module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Residual
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Size
import Mathlib.Tactic

/-! Fourth moment of the first divided derivative of an extensive
form. A bounded linear reading changes the one-site part of the
drift and the cost of the diagonal terms only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

def firstCost (β K : ℝ) :=
  4 + 5 * scale β +
    (8 * scale β ^ 2 * (49*K) + 2 * (5 * scale β ^ 2) + 2 * (5 * scale β))

theorem direct_le (hd : Regular d w) (hb : 0 ≤ β) (hh : |h| ≤ 1) (p : Site →+ T)
    (c : Fin N) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    |direct d w β p h c i σ ε| ≤ 4 + 5 * scale β := by
  have hs := scale_nonneg hb
  refine (abs_sub ..).trans ((add_le_add (along_le hd c i σ) ?_).trans_eq
    (by ring : 2 + (2 + scale β * 5) = 4 + 5 * scale β))
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (spin_le (σ i) c)).trans
    ((abs_add_le ..).trans (add_le_add ?_ ?_))
  · rw [abs_mul,abs_two]
    exact mul_le_of_le_one_right zero_le_two (hd.entry i i)
  rw [abs_mul]
  exact mul_le_mul (response_le hb hh p i σ ε) (rest_le hd i σ ε) (abs_nonneg _) hs

theorem bound_reduced (hd : Regular d w) (ha : Budget μ (action β p h) K a)
    (hb : 0 ≤ β) (hh : |h| ≤ 1) (i : T) :
    Bound μ (fun σ => cov (action β p h) σ (reduced d w i σ) (weight β p h i σ))
      (8 * scale β ^ 2 * (49*K) + 2 * (5 * scale β ^ 2)) := by
  let H := action (N := N) β p h
  have hx := weight_reading N hb hh p i
  have hy := sample_near hd ha hb hx (sq_nonneg _)
  have hu := Bound.of_abs μ
    (continuous_cov (H := H) Sign.continuous_action (continuous_cross d w i) hx.continuous)
    (by positivity : (0:ℝ) ≤ 2 * (5 * scale β ^ 2))
    (fun σ => cov_abs H σ (cross_le hd i σ) (hx.valid σ).bound)
  have hv := hu.mul (X := fun σ => axis σ i) ((continuous_apply i).comp Sign.continuous_axis)
    zero_le_one (fun σ => spin_le (σ i) 0)
  rw [one_mul] at hv
  unfold reduced
  simp_rw [cov_sub,cov_mul]
  exact hy.sub hv

theorem bound_f (hd : Regular d w) (ha : Budget μ (action β p h) K a)
    (hb : 0 ≤ β) (hh : |h| ≤ 1) (c : Fin N) (i : T) :
    Bound μ (fun σ => f d w β p h c σ i) (firstCost β K) := by
  let H := action (N := N) β p h
  have hs := scale_nonneg hb
  have hu := Bound.of_abs μ
    (continuous_cov (H := H) Sign.continuous_action (continuous_cross d w i)
      (continuous_raw β p h i))
    (by positivity : (0:ℝ) ≤ 2 * (5 * scale β))
    (fun σ => cov_abs H σ (cross_le hd i σ) (raw_le hb hh p i σ))
  have ht := Bound.of_abs μ
    (continuous_mean (H := H) Sign.continuous_action (continuous_direct d w β p h c i))
    (by positivity : (0:ℝ) ≤ 4 + 5 * scale β)
    (fun σ => mean_abs H σ (direct_le hd hb hh p c i σ))
  have hv := ((bound_reduced hd ha hb hh i).add hu).mul (X := fun σ => (σ i).val c)
    (by fun_prop) zero_le_one (fun σ => spin_le (σ i) c)
  rw [one_mul] at hv
  exact ht.sub hv

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
end
