module

public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
import Mathlib.Tactic

/-! Normalized densities on a common finite product of spheres.
Comparing two configurations at once cancels both partition functions
and both arbitrary constants in the exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp

open MeasureTheory
open LeeYang (mean partition prior)

variable {N : ℕ+} {I : Type} [Fintype I]
    {H G U F : (I → Spin N) → ℝ} {s : Set (I → Spin N)} {ε δ c d A : ℝ}

def density (H : (I → Spin N) → ℝ) (σ : I → Spin N) :=
  Real.exp (H σ) / partition H

theorem density_pos (hH : Continuous H) (σ : I → Spin N) :
    0 < density H σ :=
  div_pos (Real.exp_pos _) (LeeYang.partition_pos hH)

theorem continuous_density (hH : Continuous H) : Continuous (density H) :=
  hH.rexp.div_const _

theorem density_integrable (hH : Continuous H) : Integrable (density H) (prior I N) :=
  (continuous_density hH).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem density_total (hH : Continuous H) :
    (∫ σ, density H σ ∂prior I N) = 1 := by
  unfold density
  rw [integral_div]
  exact div_self (LeeYang.partition_pos hH).ne'

theorem density_mean (H F : (I → Spin N) → ℝ) :
    mean H F = ∫ σ, F σ * density H σ ∂prior I N := by
  simp only [mean,density,← mul_div_assoc,integral_div]

theorem density_event (H : (I → Spin N) → ℝ) (s : Set (I → Spin N)) :
    mean H (s.indicator fun _ => 1) = ∫ σ, s.indicator (density H) σ ∂prior I N := by
  rw [density_mean]
  simp only [← Set.indicator_mul_left,one_mul]

theorem density_pair (hH : Continuous H) (hG : Continuous G)
    (hx : ∀ σ ∈ s, |(H σ - c) - U σ| ≤ δ)
    (hy : ∀ σ ∈ s, |(G σ - d) - U σ| ≤ δ) (ha : Real.exp (4*δ) ≤ A)
    {σ τ : I → Spin N} (hσ : σ ∈ s) (hτ : τ ∈ s) :
    density H σ * density G τ ≤ A * density G σ * density H τ := by
  have he : Real.exp (H σ) * Real.exp (G τ) ≤ A * (Real.exp (G σ) * Real.exp (H τ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [(abs_le.mp (hx σ hσ)).2,(abs_le.mp (hx τ hτ)).1,
      (abs_le.mp (hy σ hσ)).1,(abs_le.mp (hy τ hτ)).2]
  have hp := LeeYang.partition_pos hH
  have hq := LeeYang.partition_pos hG
  unfold density
  rw [mul_assoc A,div_mul_div_comm,div_mul_div_comm,← mul_div_assoc A,mul_comm (partition G)]
  exact div_le_div_of_nonneg_right he (by positivity)

theorem density_le (hH : Continuous H) (hG : Continuous G)
    (hs : MeasurableSet s) (hA : 0 ≤ A)
    (hbad : mean G (sᶜ.indicator fun _ => 1) ≤ ε)
    {σ : I → Spin N}
    (hp : ∀ τ ∈ s, density H σ * density G τ ≤ A * density G σ * density H τ) :
    density H σ ≤ A * density G σ + ε * density H σ := by
  have h₁ := density_integrable hH
  have h₂ := density_integrable hG
  have h₃ := (h₂.indicator hs.compl).mul_const (density H σ)
  have hu := density_pos hH σ
  have hv := density_pos hG σ
  have hq (τ : I → Spin N) : density H σ * density G τ ≤ A * density G σ * density H τ +
      sᶜ.indicator (density G) τ * density H σ := by
    by_cases ht : τ ∈ s
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht),zero_mul,add_zero]
      exact hp τ ht
    rw [Set.indicator_of_mem (Set.mem_compl ht),mul_comm (density G τ)]
    exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hA hv.le) (density_pos hH τ).le)
  have hi := integral_mono (h₂.const_mul (density H σ))
    ((h₁.const_mul (A * density G σ)).fun_add h₃) hq
  rw [integral_add (h₁.const_mul _) h₃,integral_const_mul,integral_const_mul,
    integral_mul_const,density_total hH,density_total hG,mul_one,mul_one] at hi
  rw [density_event] at hbad
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hbad hu.le))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp
end
