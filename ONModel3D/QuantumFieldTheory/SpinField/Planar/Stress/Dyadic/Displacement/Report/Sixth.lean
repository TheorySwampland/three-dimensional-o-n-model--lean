module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Bound

/-!
# Magnetic polynomial approximation in sixth moment
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter

namespace Window

variable {m : ℕ} {C ε : ℝ}

theorem weighted_sixth (W : Window ν C m r) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 ≤ C) (hr : 1 ≤ r) (he : 0 < ε)
    (hX : IsBoundedObservable X)
    (h : ∀ σ, |X σ| ≤ ε * Real.exp (Signal.rate (27*C^2)/6 * ‖W.signal σ‖ ^ 2)) :
    moment (3*r) X ≤ ε^6 * (1 + (m:ℝ)*2) := by
  let μ := freeCube (2*(3*r))
  have hi : Integrable (fun σ => Real.exp (Signal.rate (27*C^2) * ‖W.signal σ‖^2))
      μ.toMeasure :=
    (continuous_const.mul (W.continuous.norm.pow 2)).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hh (σ : SpinConfiguration 2) : |X σ| ^ 6 ≤ ε^6 *
      Real.exp (Signal.rate (27*C^2) * ‖W.signal σ‖^2) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (h σ) 6).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    norm_num
    ring
  refine (integral_mono ((bounded_pow hX 6).integrable μ) (hi.const_mul (ε^6)) hh).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (W.exponential hν hC hr) (pow_nonneg he.le 6)

theorem eventual_polynomial (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (m : ℕ) {noise : ProbabilityMeasure ℝ} (hn : noise.toMeasure ≪ volume)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ (r : ℕ), 1 ≤ r → ∀ (W : Window ν C m r)
      (q : (Fin m → ℝ) → ℝ), Gap.Report.Test q 1 →
      ∃ Y ∈ Fold.polynomial ν n r, moment (3*r) (W.value noise q - Y) ≤ d := by
  let ε := min 1 (d / (1 + (m:ℝ)*2))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε^6 * (1 + (m:ℝ)*2) ≤ d :=
    (le_div_iff₀ (by positivity : 0 < 1 + (m:ℝ)*2)).mp
      ((pow_le_of_le_one he.le (min_le_left _ _) (by decide : (6:ℕ) ≠ 0)).trans
        (min_le_right _ _))
  have ha : 0 < Signal.rate (27*C^2)/6 :=
    div_pos (Signal.rate_pos _) (by norm_num)
  filter_upwards [Expansion.eventually_fit ν C m hn ha he] with n h r hr W q hq
  obtain ⟨Y,hY,happ⟩ := h r W q hq
  have hX := W.value_test noise hq
  have hb : IsBoundedObservable (W.value noise q) := ⟨hX.1,1,hX.2⟩
  exact ⟨Y,hY,(W.weighted_sixth hν hC.le hr he (hb.sub (Expansion.bounded hY)) happ).trans he'⟩

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
