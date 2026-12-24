module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ExponentialField
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Moment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Exponential

/-! Exponential moments of the joint field are bounded at large scales. The current
is controlled by its square norm and the spin by the infrared bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase
open Amplitude (ergodic_of_phase)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

theorem integrable_continuous {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Integrable F ν.toMeasure := hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem exists_jointField_exponential_bound (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (y : SpinSpace N) (v : Test) (s : ℝ) : ∃ C : ℝ, ∀ᶠ r in atTop,
      (∫ σ, Real.exp (s * |jointField β T (magnetization ν) y r v σ|) ∂ν.toMeasure) ≤ C := by
  obtain ⟨A, _, h1⟩ := exists_currentField_exponential_bound hβ hν hT
  obtain ⟨B, _, h2⟩ := exists_fluctuation_exponential_bound
  let u : Fin 3 → QuantumFieldTheory.SpinField.Critical.RealTest := fun i => v (some i)
  let K := dot u u + 1
  let E := sampleSeminorm N (directionTest y (v none))
  let P := Real.exp (A * (2*s)^2 * K) + Real.exp ((2*s)^2 * (B / β * E^2) / 2)
  have hK : dot u u < K := lt_add_one _
  refine ⟨P + P, ?_⟩
  filter_upwards [h1 u K hK (2*s), h1 u K hK (-(2*s)),
    eventually_ge_atTop (⟨1, zero_lt_one⟩ : Scale)] with r h3 h4 hr
  have hr' : 1 ≤ r.val := hr
  have h5 (t : ℝ) := h2 (ergodic_of_phase hβ hν) hβ rfl hr' (directionTest y (v none)) t
  have h6 := h5 (2*s)
  have h7 := h5 (-(2*s))
  rw [neg_sq] at h4 h7
  let X (σ : SpinConfiguration N) := currentField β T r u σ
  let Y (σ : SpinConfiguration N) := fluctuation (magnetization ν) r σ (directionTest y (v none))
  have hX : Continuous X := continuous_currentField r u
  have hY : Continuous Y := continuous_spinField (magnetization ν) y r (v none)
  have he (t : ℝ) : Integrable (fun σ => Real.exp (t * X σ) + Real.exp (t * Y σ)) ν.toMeasure :=
    integrable_continuous (by fun_prop)
  have hj : Continuous (jointField β T (magnetization ν) y r v) := continuous_jointField _ _ _ _
  have hle : (∫ σ, Real.exp (s * |jointField β T (magnetization ν) y r v σ|) ∂ν.toMeasure) ≤
      ∫ σ, ((Real.exp (2*s * X σ) + Real.exp (2*s * Y σ)) +
        (Real.exp (-(2*s) * X σ) + Real.exp (-(2*s) * Y σ))) ∂ν.toMeasure := by
    refine integral_mono (integrable_continuous (by fun_prop)) ((he _).add (he _)) fun σ => ?_
    have hs (t : ℝ) : Real.exp (t * (X σ + Y σ)) ≤ Real.exp (2*t * X σ) + Real.exp (2*t * Y σ) := by
      rcases le_total (t * X σ) (t * Y σ) with h | h
      · refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
        linarith only [h]
      · refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
        linarith only [h]
    have h8 := hs s
    have h9 := hs (-s)
    rw [show 2 * -s = -(2*s) by ring] at h9
    change Real.exp (s * |X σ + Y σ|) ≤ _
    have p1 := Real.exp_nonneg (2*s * X σ)
    have p2 := Real.exp_nonneg (2*s * Y σ)
    have p3 := Real.exp_nonneg (-(2*s) * X σ)
    have p4 := Real.exp_nonneg (-(2*s) * Y σ)
    rcases abs_choice (X σ + Y σ) with h | h <;> rw [h]
    · linarith only [h8, p3, p4]
    · rw [mul_neg, ← neg_mul]
      linarith only [h9, p1, p2]
  refine hle.trans ?_
  rw [integral_add (he _) (he _),
    integral_add (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop)),
    integral_add (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop))]
  exact add_le_add (add_le_add h3 h6) (add_le_add h4 h7)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
