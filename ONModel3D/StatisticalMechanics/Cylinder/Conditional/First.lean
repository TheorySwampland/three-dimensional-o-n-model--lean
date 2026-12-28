module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Blind
import Mathlib.Tactic

/-! Uniform fourth moment of the visible first derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}

open MeasureTheory

def firstCost (β K : ℝ) := 2 * (2 + scale β) +
  (4 * scale β ^ 2 * (49 * K) + 2 * (2 * scale β ^ 2) + 2 * (2 * scale β))

theorem cross_le (i : T) (σ : T → Spin N) (ε : T → ℤˣ) : |cross i σ ε| ≤ 2 := by
  have hv : 0 < (Fintype.card T : ℝ) := by positivity
  rw [cross, abs_div, abs_of_pos hv, div_le_iff₀ hv, abs_mul, abs_two, abs_mul, bit_abs, one_mul]
  exact mul_le_mul_of_nonneg_left (rest_le _ _ _) zero_le_two

theorem raw_le (hb : 0 ≤ β) (hh : |h| ≤ 1) (p : Site →+ T) (i : T)
    (σ : T → Spin N) (ε : T → ℤˣ) : |raw β p h i σ ε| ≤ scale β := by
  rw [raw, abs_mul, bit_abs, one_mul]
  exact source_le hb hh p i σ ε

theorem direct_le (hb : 0 ≤ β) (hh : |h| ≤ 1) (p : Site →+ T) (c : Fin N) (i : T)
    (σ : T → Spin N) (ε : T → ℤˣ) : |direct β p h c i σ ε| ≤ 2 * (2 + scale β) := by
  have hn := scale_nonneg hb
  have hv : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have hm : |1 + response β p h i σ ε * rest i σ ε| ≤ 1 + scale β * Fintype.card T := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    exact add_le_add le_rfl (mul_le_mul (response_le hb hh p i σ ε) (rest_le _ _ _)
      (abs_nonneg _) hn)
  have hx : |(σ i).val c * (1 + response β p h i σ ε * rest i σ ε)| ≤
      1 + scale β * Fintype.card T := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (spin_le _ _)).trans hm
  rw [direct, abs_div, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card T : ℝ)),
    div_le_iff₀ (by positivity), abs_mul, abs_two]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_two).trans ?_
  linarith only [along_le c σ, hv, hx]

variable {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ] {K : ℝ} {a : T → T → ℝ}

theorem Budget.bound_reduced (ha : Budget μ (action β p h) K a)
    (hb : 0 ≤ β) (hh : |h| ≤ 1) (i : T) :
    Bound μ (fun σ => cov (action β p h) σ (reduced i σ) (weight β p h i σ))
      (4 * scale β ^ 2 * (49 * K) + 2 * (2 * scale β ^ 2)) := by
  let H := action (N := N) β p h
  have hx := weight_reading N hb hh p i
  have hd := ha.sample_near hb hx (sq_nonneg _)
  have hu := Bound.of_abs μ
    (continuous_cov (H := H) Sign.continuous_action (continuous_cross i) hx.continuous)
    (by positivity : (0:ℝ) ≤ 2 * (2 * scale β ^ 2))
    (fun σ => cov_abs H σ (cross_le i σ) (hx.valid σ).bound)
  have hv := hu.mul (X := fun σ => axis σ i) ((continuous_apply i).comp Sign.continuous_axis)
    zero_le_one (fun σ => spin_le (σ i) 0)
  rw [one_mul] at hv
  unfold reduced
  simp_rw [cov_sub,cov_mul]
  exact hd.sub hv

theorem Budget.bound_f (ha : Budget μ (action β p h) K a)
    (hb : 0 ≤ β) (hh : |h| ≤ 1) (c : Fin N) (i : T) :
    Bound μ (fun σ => f β p h c σ i) (firstCost β K) := by
  let H := action (N := N) β p h
  have hs := scale_nonneg hb
  have hu := Bound.of_abs μ
    (continuous_cov (H := H) Sign.continuous_action (continuous_cross i) (continuous_raw β p h i))
    (by positivity : (0:ℝ) ≤ 2 * (2 * scale β))
    (fun σ => cov_abs H σ (cross_le i σ) (raw_le hb hh p i σ))
  have hd := Bound.of_abs μ
    (continuous_mean (H := H) Sign.continuous_action (continuous_direct β p h c i))
    (by positivity : (0:ℝ) ≤ 2 * (2 + scale β))
    (fun σ => mean_abs H σ (direct_le hb hh p c i σ))
  have hv := ((ha.bound_reduced hb hh i).add hu).mul (X := fun σ => (σ i).val c)
    (by fun_prop) zero_le_one (fun σ => spin_le (σ i) c)
  rw [one_mul] at hv
  exact hd.sub hv

theorem Budget.bound_derivative (ha : Budget μ (action β p h) K a)
    (hb : 0 ≤ β) (hh : |h| ≤ 1) (c : Fin N) (i : T) :
    Bound μ (fun σ => derivative β p h c σ i) (firstCost β K) := by
  have hd := (ha.bound_f hb hh c i).mul (X := fun σ => axis σ i)
    ((continuous_apply i).comp Sign.continuous_axis) zero_le_one (fun σ => spin_le (σ i) 0)
  rw [one_mul] at hd
  simp_rw [derivative_eq]
  exact hd

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
