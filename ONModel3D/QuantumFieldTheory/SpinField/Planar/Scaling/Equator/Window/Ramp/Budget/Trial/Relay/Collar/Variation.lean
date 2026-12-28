module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded intermediate observable converts the aligned deficit
to the total variation of the sign-averaged prediction at that
intermediate scale. This comparison is pointwise in the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Exterior (read updates_kernel)
open Angle

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {A C D S : Finset Site}
open LayerBridge.Surface
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

def variation (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D A : Finset Site)
    (σ : SpinConfiguration 2) :=
  ∫ y, |signAverage β μ D A σ y - 1| ∂base μ A

theorem continuous_variation (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D A : Finset Site) : Continuous (variation β μ D A) := by
  let f (σ : SpinConfiguration 2) (y : Pattern 2 A) := |signAverage β μ D A σ y - 1|
  have hc : Continuous f.uncurry := ((joint_signAverage _ _ _ _).sub continuous_const).abs
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := base μ A) hc isCompact_univ

theorem sign_mass (hr : ResamplesWindow β A μ) (hd : A ⊆ D) (σ : SpinConfiguration 2) :
    (∫ y, signAverage β μ D A σ y ∂base μ A) = 1 := by
  have hi (τ) : Integrable (channel β μ D A τ) (base μ A) :=
    (continuous_channel _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [signAverage, integral_div, integral_add (hi _) (hi _), channel_mass hr hd]
  norm_num

private theorem centered_test {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {f k : Z → ℝ}
    (hf : Continuous f) (hk : Continuous k)
    (h₁ : (∫ z, f z ∂ρ) = 1) (h₂ : (∫ z, k z ∂ρ) = 1)
    (hb : ∀ z, 0 < f z ∧ f z ≤ 2) :
    |1 - ∫ z, f z * k z ∂ρ| ≤ ∫ z, |k z - 1| ∂ρ := by
  have hi := hf.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  have hj := hk.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  have hm : Integrable (fun z => f z * k z) ρ :=
    (hf.mul hk).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (∫ z, (1 - f z) * (k z - 1) ∂ρ) = 1 - ∫ z, f z * k z ∂ρ := by
    simp only [sub_mul, one_mul]
    simp only [mul_sub, mul_one]
    have h₃ : Integrable (fun z => k z - 1) ρ := hj.sub (integrable_const _)
    have h₄ : Integrable (fun z => f z * k z - f z) ρ := hm.sub hi
    rw [integral_sub h₃ h₄, integral_sub hm hi, integral_sub hj (integrable_const _),
      h₁, h₂, integral_const, probReal_univ, one_smul]
    ring
  rw [← he]
  refine abs_integral_le_integral_abs.trans ?_
  have h : Continuous fun z => |k z - 1| := (hk.sub continuous_const).abs
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (h.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ fun z => ?_)
  dsimp only
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
    ⟨by linarith only [(hb z).2], by linarith only [(hb z).1]⟩)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem prediction_error (a : FreeReference ν μ D)
    (hc : C ⊆ S) (ha : neighborhood S \ S ⊆ A) (hs : S ⊆ D) (hd : A ⊆ D)
    (ht : 0 < harmonic betaChi μ S C 1) (hu : harmonic betaChi μ S C 1 ≤ 1 / 8)
    (σ : SpinConfiguration 2) :
    |1 - ground betaChi μ D C σ (aligned C)| ≤ variation betaChi μ D A σ := by
  have hi := a.invariant C (hc.trans hs)
  have hr := (a.inside A hd).window
  rw [← prediction hi hr hc ha hs hd σ]
  exact centered_test (base μ A) (continuous_density _ _ _ _ _)
    (continuous_curry σ (joint_signAverage _ _ _ _)) (mass hi (a.inside S hs) hc ha)
    (sign_mass hr hd σ) (density_bounds betaChi_pos.le hi (a.inside C (hc.trans hs)).window
      hc ht hu (a.orthogonal S hs C hc))

theorem deficit (a : FreeReference ν μ D)
    (hc : C ⊆ S) (ha : neighborhood S \ S ⊆ A) (hs : S ⊆ D) (hd : A ⊆ D)
    (ht : 0 < harmonic betaChi μ S C 1) (hu : harmonic betaChi μ S C 1 ≤ 1 / 8)
    (ht' : 0 < harmonic betaChi μ D C 1) (hu' : harmonic betaChi μ D C 1 ≤ 1 / 8)
    (σ : SpinConfiguration 2) :
    1 - fraction betaChi μ D C σ ≤
      variation betaChi μ D A σ + 8 * harmonic betaChi μ D C 2 := by
  have hh := hc.trans hs
  have hi := a.invariant C hh
  have h₁ := one_le_peak betaChi_pos.le hi a.inside hh ht'
  have h₂ := (peak_upper betaChi_pos.le μ hh hu' (a.orthogonal D le_rfl C hh)).2
  have hf := fraction_le_one betaChi_pos.le hi (a.inside C hh).window hh ht' σ
  have he := (abs_le.mp (prediction_error a hc ha hs hd ht hu σ)).2
  refine (le_mul_of_one_le_left (sub_nonneg.mpr hf) h₁).trans ?_
  rw [fraction, mul_sub, mul_one, mul_div_cancel₀ _ (peak_pos _ _ _ _).ne']
  linarith only [h₂, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
