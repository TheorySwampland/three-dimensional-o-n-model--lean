module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Block.Calibration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A block radius of order N divided by u squared costs eight
powers of u for all pairs. The ninth power from the energy estimate
pays for this and for a prescribed inverse power of the separation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Chain

open Filter MeasureTheory StatisticalMechanics
open Equator.Window.Bridge (Calibration)
open Block (energy energy_ratio)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D ν B A m u : ℝ} {R N : ℕ}

private theorem saving (a : Calibration μ D C ν) (m : ℝ) (hu : 81 ≤ u)
    (hR : 1 ≤ R) (hN : u^2 * R ≤ N) :
    energy μ m (80*R) ≤ C^2 * 81^5 * energy μ m N / u^9 := by
  have hu' : 0 < u := by linarith
  have hX := NonGaussian.Threshold.boxSum_pos a.free N
  have hx : 0 ≤ energy μ m N := by unfold energy; positivity
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hr' : 80*R ≤ N := by
    have h₀ : 80 ≤ u^2 := (show (80:ℝ) ≤ 81^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hu 2)
    exact_mod_cast (mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg R)).trans hN
  have hd : (((80*R:ℕ):ℝ)+1)/(N+1) ≤ 81/u^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have he := mul_le_mul_of_nonneg_right hr (sq_nonneg u)
    linarith only [he,hN]
  apply le_of_sq_le_sq _ (by positivity)
  refine (energy_ratio a m hr').trans ?_
  calc
    _ ≤ C^4 * (81/u^2)^9 * energy μ m N ^ 2 := by gcongr
    _ = 1/81 * (C^2 * 81^5 * energy μ m N / u^9)^2 := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (by norm_num)

theorem power (a : Calibration μ D C ν) (B A : ℝ) (p k : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {u : ℝ} {N R : ℕ} {m : ℝ},
      L^(p+k+2) ≤ u → 1 ≤ R → u^2*R ≤ N → (N:ℝ) ≤ 2*u^2*R → energy μ m N ≤ L^p →
      R ≤ N ∧ energy μ m (80*R) ≤ 1 ∧
      (2*B)^2 * ((N:ℝ)/R)^4 * (2 * energy μ m (80*R) + A/u^9) ≤ 1/L^k := by
  filter_upwards [eventually_ge_atTop (81:ℝ),eventually_ge_atTop (C^2 * 81^5),
    eventually_ge_atTop A,eventually_ge_atTop (48 * (2*B)^2)] with L hL hC hA hB
  intro u N R m hu hr hN hN' hm
  have h₁ : 1 ≤ L := by linarith only [hL]
  have h₂ : L ≤ u := (le_self_pow₀ h₁ (by omega : p+k+2 ≠ 0)).trans hu
  have h₃ := h₁.trans h₂
  have hr' : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hX := NonGaussian.Threshold.boxSum_pos a.free N
  have hx : 0 ≤ energy μ m N := by unfold energy; positivity
  have hs := saving a m (hL.trans h₂) hr hN
  have hd : energy μ m (80*R) ≤ L^(p+1)/u^9 := by
    refine hs.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [pow_succ' L p]
    exact mul_le_mul hC hm hx (by positivity)
  have hp : L^(p+1) ≤ u := (pow_le_pow_right₀ h₁ (by omega : p+1 ≤ p+k+2)).trans hu
  have hp' : L ≤ L^(p+1) := le_self_pow₀ h₁ (by omega)
  have hn : (N:ℝ)/R ≤ 2*u^2 := (div_le_iff₀ hr').mpr hN'
  refine ⟨?_,hd.trans ((div_le_one (by positivity)).mpr
    (hp.trans (le_self_pow₀ h₃ (by decide)))),?_⟩
  · exact_mod_cast (le_mul_of_one_le_left hr'.le (one_le_pow₀ (n := 2) h₃)).trans hN
  have hb : 2 * energy μ m (80*R) + A/u^9 ≤ 3 * (L^(p+1)/u^9) := by
    linarith only [hd,div_le_div_of_nonneg_right (hA.trans hp') (by positivity : 0 ≤ u^9)]
  calc
    _ ≤ (2*B)^2 * (2*u^2)^4 * (3 * (L^(p+1)/u^9)) := by
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
      gcongr
    _ = 48 * (2*B)^2 * L^(p+1)/u := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      refine le_trans ?_ hu
      calc
        _ ≤ L * L^(p+1) * L^k := by gcongr
        _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Chain
end
