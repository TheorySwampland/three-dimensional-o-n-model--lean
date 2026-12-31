module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Density
import Mathlib.Tactic

/-! On the common event use the multiplicative estimate. Elsewhere
only the two exceptional probabilities are charged to the test. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp

open MeasureTheory
open LeeYang (mean prior)

variable {N : ℕ+} {I : Type} [Fintype I]
    {H G U F : (I → Spin N) → ℝ} {s : Set (I → Spin N)} {ε δ c d A B : ℝ}

private theorem integrand (hH : Continuous H) (hG : Continuous G)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hf : ∀ σ, F σ ∈ Set.Icc 0 B)
    (hp : ∀ σ ∈ s, density H σ ≤ A * density G σ + ε * density H σ) (σ : I → Spin N) :
    F σ * density H σ ≤ A * (F σ * density G σ) + (B * ε) * density H σ +
      B * sᶜ.indicator (density H) σ := by
  have hu := density_pos hH σ
  have hv := density_pos hG σ
  obtain ⟨h₀,h₁⟩ := hf σ
  by_cases hs : σ ∈ s
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hs),mul_zero,add_zero]
    refine (mul_le_mul_of_nonneg_left (hp σ hs) h₀).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hε hu.le)]
  rw [Set.indicator_of_mem (Set.mem_compl hs)]
  exact (mul_le_mul_of_nonneg_right h₁ hu.le).trans (le_add_of_nonneg_left (by positivity))

theorem mean_bound (hH : Continuous H) (hG : Continuous G) (hs : MeasurableSet s)
    (hx : ∀ σ ∈ s, |(H σ - c) - U σ| ≤ δ)
    (hy : ∀ σ ∈ s, |(G σ - d) - U σ| ≤ δ)
    (ha : Real.exp (4*δ) ≤ A) (hε : 0 ≤ ε)
    (hp : mean H (sᶜ.indicator fun _ => 1) ≤ ε)
    (hq : mean G (sᶜ.indicator fun _ => 1) ≤ ε)
    (hF : Continuous F) (hB : 0 ≤ B) (hf : ∀ σ, F σ ∈ Set.Icc 0 B) :
    mean H F ≤ A * mean G F + B * (ε + ε) := by
  have hA := (Real.exp_pos _).le.trans ha
  have hu (σ) (hσ : σ ∈ s) : density H σ ≤ A * density G σ + ε * density H σ :=
    density_le hH hG hs hA hq fun _ hτ => density_pair hH hG hx hy ha hσ hτ
  have hi : Integrable (fun σ => F σ * density H σ) (prior I N) :=
    (hF.mul (continuous_density hH)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => F σ * density G σ) (prior I N) :=
    (hF.mul (continuous_density hG)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hl := (density_integrable hH).const_mul (B*ε)
  have hm := ((density_integrable hH).indicator hs.compl).const_mul B
  have hn := integral_mono hi (((hj.const_mul A).fun_add hl).fun_add hm)
    (integrand hH hG hB hA hε hf hu)
  rw [integral_add ((hj.const_mul A).fun_add hl) hm,integral_add (hj.const_mul A) hl,
    integral_const_mul,integral_const_mul,integral_const_mul,density_total hH,mul_one] at hn
  rw [density_event] at hp
  rw [density_mean,density_mean,mul_add,← add_assoc]
  exact hn.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hB))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp
