module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Moment.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Power
import ONModel3D.StatisticalMechanics.GibbsLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A product bound relative to two auxiliary laws gives a
three-halves moment in the original state. Each change of density
is paid for by one of the two exact marginal normalizations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open NonGaussian (betaChi)
open Stress.Fixed.Gap.Fourth (ratio ratio_continuous ratio_pos)
local notation "Ω" => SpinConfiguration 2

private theorem power {k C x y : ℝ} (hk : 0 ≤ k) (hc : 1 ≤ C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : k ≤ C * (x*y)) :
    k ^ (3/2:ℝ) ≤ (C/2) * (k*x + k*y) := by
  have hc₀ := zero_le_one.trans hc
  have h₁ := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hc₀ hc) (mul_nonneg hx hy)
  have h₂ := mul_le_mul_of_nonneg_left (sq_nonneg (x-y)) (sq_nonneg C)
  have h₃ : k ≤ (C/2 * (x+y))^2 := by linarith only [h,h₁,h₂]
  rw [power_sqrt hk]
  refine (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_iff.mpr ⟨mul_nonneg (div_nonneg hc₀ zero_le_two) (add_nonneg hx hy), h₃⟩))
      hk).trans_eq ?_
  ring

variable {ν : ProbabilityMeasure Ω} {A D : Finset Site} {K : Ω × Ω → ℝ} {C : ℝ}

theorem Edge.product_moment (hK : Edge ν A D K) (hC : 1 ≤ C) {X Y : Ω → ℝ}
    (hx : Continuous X) (hy : Continuous Y) (hx₀ : ∀ σ, 0 ≤ X σ) (hy₀ : ∀ τ, 0 ≤ Y τ)
    (hx₁ : (∫ σ, X σ ∂ν.toMeasure) = 1) (hy₁ : (∫ τ, Y τ ∂ν.toMeasure) = 1)
    (h : ∀ᵐ q ∂ν.toMeasure.prod ν.toMeasure, K q ≤ C * (X q.1 * Y q.2)) :
    Moment ν.toMeasure K C := by
  let μ := ν.toMeasure.prod ν.toMeasure
  let P (q : Ω × Ω) := K q * X q.1
  let Q (q : Ω × Ω) := K q * Y q.2
  have hp : Integrable P μ := compact_integrable (hK.continuous.mul (hx.comp continuous_fst))
  have hq : Integrable Q μ := compact_integrable (hK.continuous.mul (hy.comp continuous_snd))
  have hu : (∫ q, P q ∂μ) = 1 := by
    rw [integral_prod P hp]
    simp only [P, integral_mul_const, hK.row, one_mul, hx₁]
  have hv : (∫ q, Q q ∂μ) = 1 := by
    rw [integral_prod_symm Q hq]
    simp only [Q, integral_mul_const, hK.column, one_mul, hy₁]
  have hi := compact_integrable (μ := μ) (continuous_power hK.continuous)
  refine ⟨hi, (integral_mono_ae hi ((hp.add hq).const_mul (C/2)) ?_).trans_eq ?_⟩
  · exact h.mono fun q hh => power (hK.joint.nonneg q) hC (hx₀ q.1) (hy₀ q.2) hh
  rw [integral_const_mul, integral_add' hp hq, hu, hv]
  ring

theorem Edge.moment (hν : IsFreeBoundaryState betaChi ν) (hK : Edge ν A D K) (hC : 1 ≤ C)
    (h : A ⊆ D) (η θ : ProbabilityMeasure Ω)
    (hη : ResamplesWindow betaChi A η) (hθ : ResamplesWindow betaChi (neighborhood D \ D) θ)
    (hu : ∀ F : Ω → Ω → ℝ, Continuous F.uncurry → (∀ σ τ, 0 ≤ F σ τ) →
      (∀ τ, DependsOn (fun σ => F σ τ) (A : Set Site)) →
      (∀ σ, DependsOn (F σ) ((neighborhood D \ D : Finset Site) : Set Site)) →
      (∫ σ, F σ σ ∂ν.toMeasure) ≤ C * ∫ σ, ∫ τ, F σ τ ∂θ.toMeasure ∂η.toMeasure) :
    Moment ν.toMeasure K C := by
  have hg := free_isGibbs hν
  have ha := (inRegion_of_gibbs hg D A h).window
  have hb := resamplesWindow_of_gibbs hg (neighborhood D \ D)
  exact hK.product_moment hC (ratio_continuous _ _ _) (ratio_continuous _ _ _)
    (fun _ => (ratio_pos ..).le) (fun _ => (ratio_pos ..).le)
    (ratio_mean ha hη) (ratio_mean hb hθ) (hK.dominated ha hb hη hθ hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall
