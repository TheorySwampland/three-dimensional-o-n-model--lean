module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Bulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the cost of the final tests and the signed sums.
The range of admissible thresholds is independent of the desired
power of the exceptional mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Real

theorem thin_power {g ε C : ℝ} {K M : ℕ} (hg : 0 < g) (hg' : g ≤ 1/40)
    (hε : 0 < ε) (hC : 0 ≤ C) (hM : 1 ≤ M) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
    ∀ τ V : ℝ, 0 ≤ τ → τ ≤ g/2 → V ≤ C*d^(-(1/10:ℝ)) →
      d^(τ+ε) ≤ 1/2 ∧ d + 2 * ((K:ℝ) * (4*d^g) + V*sqrt d) + d^(τ+ε) ≤ d^τ/2 ∧
      d^(6*(M:ℝ)) + 2 * (d^(6*(M:ℝ)) + V*(C*d^(8*(M:ℝ)))) ≤ d^(5*(M:ℝ)) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨δ,hδ,hδ',h⟩ := absorb_power (4*(1+8*K+2*C)) (g/2) g (by linarith)
  obtain ⟨μ,hμ,_,h'⟩ := absorb_power (3+2*C^2) (5*(M:ℝ)) (6*(M:ℝ)) (by linarith)
  obtain ⟨γ,hγ,_,hγ'⟩ := absorb_log 4 0 hε
  refine ⟨min δ (min μ γ), by positivity, (min_le_left _ _).trans hδ', ?_⟩
  intro d hd hd' τ V hτ hτ' hV
  obtain ⟨hdδ,hd₀⟩ := le_min_iff.mp hd'
  obtain ⟨hdμ,hdγ⟩ := le_min_iff.mp hd₀
  have hd₁ := hdδ.trans hδ'
  have hp := hγ' _ hd hdγ
  rw [pow_zero, mul_one] at hp
  have hh := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hd.le τ)
  have ht : 4*d^(τ+ε) ≤ d^τ := by rw [Real.rpow_add hd]; linarith only [hh]
  have hv (k : ℝ) : V*d^k ≤ C*d^(-(1/10:ℝ)+k) := by
    rw [Real.rpow_add hd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hd.le _)
  refine ⟨by linarith only [ht, Real.rpow_le_one hd.le hd₁ hτ], ?_, ?_⟩
  · have h₁ : V*sqrt d ≤ C*d^g := by
      rw [Real.sqrt_eq_rpow]
      exact (hv _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith only [hg'])) hC)
    have h₂ : d ≤ d^g := (Real.rpow_one d).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith only [hg']))
    have h₃ := (h d hd hdδ).trans (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hτ')
    linarith only [ht,h₁,h₂,h₃]
  have h₁ := (hv (8*(M:ℝ))).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith only [hm] :
      6*(M:ℝ) ≤ -(1/10:ℝ)+8*M)) hC)
  linarith only [mul_le_mul_of_nonneg_left h₁ hC, h' d hd hdμ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
