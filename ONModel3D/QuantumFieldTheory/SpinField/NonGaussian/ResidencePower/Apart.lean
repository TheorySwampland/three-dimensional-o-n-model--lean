module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Power
import Mathlib.Tactic.Positivity

/-! At a qualifying shell the single-site part of the grid
estimate is automatic for times in the unit interval. The only
high-order input concerns distinct sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (evaluation freeState)
open Bridge Bridge.Arm Dipole
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (free_at_chi betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

open Qualification (amplitude amplitude_pos)

variable {R D m : ℕ} {ρ C Z : ℝ}

/-- Use the innermost radius once, independently of the volume. -/
theorem unit_le (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hC : 1 ≤ C)
    (hr : 0 < R) (hd : R ≤ D)
    (h : Charge.Regular (amplitude ν) (-ρ) C R) :
    1 ≤ (C / amplitude ν 1)^m * ((D:ℝ)^ρ * amplitude ν R)^m := by
  have h₁ := h 1 le_rfl hr
  have hp := amplitude_pos hν 1
  have hR := amplitude_pos hν R
  have hC' : 0 < C := zero_lt_one.trans_le hC
  rw [Nat.cast_one,Real.div_rpow zero_le_one (by positivity),Real.one_rpow,
    Real.rpow_neg (by positivity), one_div, inv_inv] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr hd) hρ) hC'.le) hR.le)
  rw [← mul_pow]
  apply one_le_pow₀
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, one_mul, ← mul_assoc]
  exact h₂

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : Site → Ω → ℝ} {S E F : Finset Site} {z : Site}
  {σ : ProbabilityMeasure (SpinConfiguration 2)}

/-- Transfer a joint law of bounded residence times to the separated
moment condition, paying only a fixed factor for the unit scale. -/
theorem markedTime_of_apart (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hC : 1 ≤ C) (hr : 0 < R) (hd : R ≤ D)
    (h : Charge.Regular (amplitude ν) (-ρ) C R)
    (hE : E ⊆ S) (hF : F ⊆ S)
    (hmeas : ∀ x ∈ S, Measurable (w x))
    (hunit : ∀ x ∈ S, ∀ s, w x s ∈ Set.Icc (0:ℝ) 1)
    (h₁ : ∀ x ∈ S, (∫ s, w x s ∂μ) ≤ first σ z x)
    (h₂ : ∀ x ∈ E, ∀ y ∈ F, second σ z x y ≤ ∫ s, w x s * w y s ∂μ)
    (hₘ : ∀ l : ℕ, 1 ≤ l → l ≤ D → ∀ u : Fin m → Site, (∀ i, u i ∈ S) →
      Pairwise (fun i j => (l : ℝ) ≤ dist (u i) (u j)) →
      (∫ s, ∏ i, w (u i) s ∂μ) ≤
        Z * ((D:ℝ)^ρ * amplitude ν R)^m * ((l:ℝ)^(-ρ))^m) :
    MarkedTime σ z E F S m D ρ
      (max Z ((C / amplitude ν 1)^m) * ((D:ℝ)^ρ * amplitude ν R)^m) := by
  have hA := amplitude_pos hν R
  refine markedTime_of_law (μ := μ) (w := w) ⟨hmeas,hunit,?_,?_⟩ (by simp) hE hF h₁ h₂
  · intro x hx
    have hi : (∫ s, w x s ^ m ∂μ) ≤ ∫ _s : Ω, (1:ℝ) ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun s =>
        pow_nonneg (hunit x hx s).1 m) (integrable_const _)
        (Eventually.of_forall fun s => pow_le_one₀ (hunit x hx s).1 (hunit x hx s).2)
    rw [integral_const, probReal_univ, one_smul] at hi
    exact hi.trans ((unit_le hν hρ hC hr hd h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · intro l hl hD u hu hs
    exact (hₘ l hl hD u hu hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
