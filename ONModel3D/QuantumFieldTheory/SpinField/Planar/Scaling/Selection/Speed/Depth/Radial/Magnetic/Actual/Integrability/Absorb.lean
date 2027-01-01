module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A fixed polynomial in an arbitrarily small exponential
price can be absorbed into the target exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Meet Real
open Word.Density (series)

variable {l : Filter ℕ} {a : ℕ → ℝ} {δ : ℝ}

def factor (d p : ℕ) := (2:ℝ)^p+(2*2^(d+1):ℝ)^p*|series|

theorem polynomial (d p : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    (C+1)^p + Word.Density.cost C d p * C * series ≤ factor d p * C^(p+1) := by
  have h₀ := zero_le_one.trans hC
  have h₂ : C+1 ≤ 2*C := by linarith
  have hv : 0 ≤ Word.Density.cost C d p := by unfold Word.Density.cost; positivity
  rw [factor,add_mul,pow_succ C p]
  refine add_le_add ?_ ?_
  · refine (pow_le_pow_left₀ (by positivity) h₂ p).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hC) (by positivity)
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hv h₀)).trans ?_
  have hw : Word.Density.cost C d p ≤ ((2*2^(d+1))*C)^p := by
    unfold Word.Density.cost
    rw [mul_right_comm 2]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h₂ (by positivity)) p
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw h₀) (abs_nonneg _)).trans_eq ?_
  rw [mul_pow]
  ring

theorem absorb (ha : PositiveScale l a) (d p : ℕ) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∀ᶠ s in l, let C := exp (c * window a s);
      (C+1)^p + Word.Density.cost C d p * C * series ≤ exp (δ * window a s) := by
  let c := δ / ((p:ℝ)+2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [ha.large,Window.slow_exp ha (Taylor.slow_const ha (factor d p)) hc] with s hs h
  have hC := one_le_exp_iff.mpr (mul_nonneg hc.le (zero_le_one.trans hs))
  refine (polynomial d p hC).trans ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_)
  rw [← Real.exp_natCast_mul,← Real.exp_add]
  congr 1
  push_cast
  unfold c
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
