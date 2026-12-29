module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single comparison along a fixed path. Both candidates are paid by
the one with larger covariance, which still belongs to the same path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal Thermal.Heat Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Real MeasureTheory
open scoped InnerProductSpace

variable {ν : Bond.State} {d D c C δ : ℝ} {p q : Site}


theorem link_self (ν : Bond.State) (p x y : Site) :
    mixedCov ν (link p p) (link x y) = 0 := by
  have hv (σ : SpinConfiguration 2) : link p p σ = 1 := by
    rw [link_read,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  simp [mixedCov_sub,hv]

theorem edge_le (ν : Bond.State) (e : LatticeBond) (x y : Site) :
    mixedCov ν (bondValue 2 e) (link x y) ≤ 2 := by
  have h (f : SpinConfiguration 2 → ℝ) (hf : ∀ σ, |f σ| ≤ 1) :
      |∫ σ, f σ ∂ν.toMeasure| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (f := f)
      (C := 1) (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hf σ)
  have ha (σ : SpinConfiguration 2) : |link x y σ| ≤ 1 := by
    simpa only [link_read,← Real.norm_eq_abs,norm_eq_of_mem_sphere,mul_one] using
      norm_inner_le_norm (𝕜 := ℝ) (σ x).val (σ y).val
  have hb (σ : SpinConfiguration 2) : |bondValue 2 e σ * link x y σ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ha σ)).trans (abs_bondValue_le e σ)
  rw [mixedCov_sub]
  refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul]
  exact (add_le_add (h _ hb) ((mul_le_of_le_one_right (abs_nonneg _) (h _ ha)).trans
    (h _ (abs_bondValue_le e)))).trans_eq (by norm_num)

theorem pay {u v w a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : 0 < a) (ha' : a ≤ 1) (hD : 0 < D) (hv' : v ≤ 2) (hw' : w ≤ 2)
    (hh : u ≤ D * v ^ a) :
    u^a + w^a ≤ (D^a+2) * (max v w)^(a*a) := by
  let b := max v w
  have hb : 0 ≤ b := hv.trans (le_max_left _ _)
  have hh' := rpow_le_rpow hu
    (hh.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hv (le_max_left _ w) ha.le) hD.le)) ha.le
  rw [mul_rpow hD.le (rpow_nonneg hb _),← rpow_mul hb] at hh'
  rw [add_mul]
  refine add_le_add hh' ((rpow_le_rpow hw (le_max_right v _) ha.le).trans ?_)
  by_cases h : b ≤ 1
  · rcases hb.eq_or_lt with h₀ | hp
    · change b^a ≤ 2 * b^(a*a)
      rw [←h₀,zero_rpow ha.ne',zero_rpow (mul_pos ha ha).ne',mul_zero]
    exact (rpow_le_rpow_of_exponent_ge hp h
      (mul_le_of_le_one_right ha.le ha')).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hb₁ := le_of_not_ge h
  exact ((rpow_le_rpow_of_exponent_le hb₁ ha').trans_eq (rpow_one b)).trans
    ((max_le hv' hw').trans (le_mul_of_one_le_right (by norm_num) (one_le_rpow hb₁ (by positivity))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
