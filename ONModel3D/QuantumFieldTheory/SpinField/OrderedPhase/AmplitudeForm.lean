module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.AmplitudeLower
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! A single compact probe of positive Dirichlet energy determines the
amplitude in every spin direction. Its covariance is a symmetric bilinear
form, so its diagonal energies also determine every mixed coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)

variable {N : ℕ+}

theorem directionTest_add_left (b c : SpinSpace N) (f : RealTest) :
    directionTest (b + c) f = directionTest b f + directionTest c f := by
  apply SchwartzMap.ext
  intro x
  rw [add_apply, directionTest_apply, directionTest_apply, directionTest_apply, smul_add]

theorem directionTest_smul_left (t : ℝ) (b : SpinSpace N) (f : RealTest) :
    directionTest (t • b) f = t • directionTest b f := by
  apply SchwartzMap.ext
  intro x
  rw [smul_apply, directionTest_apply, directionTest_apply, smul_comm]

variable {μ : FieldLaw N}
  (hi : ∀ (n : ℕ) (g : Fin n → SpinTest N),
    Integrable (fun ω : Field N => ∏ j, ω (g j)) μ.toMeasure)
  {M : SpinSpace N → SpinSpace N → ℝ}
  (hM : ∀ (b c : SpinSpace N) (f g : RealTest),
    HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
    (∫ ω, ω (directionTest b f) * ω (directionTest c g) ∂μ.toMeasure) =
      M b c * newtonPair f g)

include hM in
theorem amplitude_direction_energy (b c : SpinSpace N) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    (∫ ω, ω (directionTest b (negativeLaplace f)) * ω (directionTest c (negativeLaplace f))
      ∂μ.toMeasure) = M b c * gradientEnergy f := by
  have hc := hasCompactSupport_negativeLaplace hf
  rw [hM b c _ _ hc hc, newtonPair, integral_negativeLaplace_newton_energy f hf]

include hi hM

theorem exists_amplitudeForm :
    ∃ A : LinearMap.BilinForm ℝ (SpinSpace N), A.IsSymm ∧ ∀ b c, A b c = M b c := by
  obtain ⟨f, hf, hp⟩ := exists_energy_probe
  have he (b c : SpinSpace N) := amplitude_direction_energy hM b c f hf
  have hsym (b c : SpinSpace N) : M b c = M c b := by
    apply mul_right_cancel₀ hp.ne'
    rw [← he, ← he]
    apply integral_congr_ae
    filter_upwards with ω
    exact mul_comm _ _
  have ha (a b c : SpinSpace N) : M (a + b) c = M a c + M b c := by
    apply mul_right_cancel₀ hp.ne'
    rw [add_mul, ← he, ← he, ← he, directionTest_add_left]
    simp only [map_add, add_mul]
    exact integral_add (integrable_field_pair hi _ _) (integrable_field_pair hi _ _)
  have hs (t : ℝ) (b c : SpinSpace N) : M (t • b) c = t • M b c := by
    apply mul_right_cancel₀ hp.ne'
    rw [smul_eq_mul, mul_assoc, ← he, ← he, directionTest_smul_left]
    simp only [map_smul, smul_eq_mul, mul_assoc, integral_const_mul]
  refine ⟨LinearMap.mk₂ ℝ M ha hs ?_ ?_, ⟨hsym⟩, fun _ _ => rfl⟩
  · intro a b c
    rw [hsym, ha, hsym b a, hsym c a]
  · intro t b c
    rw [hsym, hs, hsym c b]

theorem amplitude_polarization (b c : SpinSpace N) :
    M b c = (M (b + c) (b + c) - M b b - M c c) / 2 := by
  obtain ⟨A, hA, he⟩ := exists_amplitudeForm hi hM
  simpa only [he] using hA.polarization b c

/-- Even for two different field laws, the same diagonal moments of one
positive-energy probe in every direction give the same full amplitude. -/
theorem amplitude_eq_of_diagonal_energy {μ' : FieldLaw N}
    (hi' : ∀ (n : ℕ) (g : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ j, ω (g j)) μ'.toMeasure)
    {M' : SpinSpace N → SpinSpace N → ℝ}
    (hM' : ∀ (b c : SpinSpace N) (f g : RealTest),
      HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
      (∫ ω, ω (directionTest b f) * ω (directionTest c g) ∂μ'.toMeasure) =
        M' b c * newtonPair f g)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) (hp : 0 < gradientEnergy f)
    (he : ∀ b : SpinSpace N, (∫ ω, (ω (directionTest b (negativeLaplace f))) ^ 2 ∂μ.toMeasure) =
      ∫ ω, (ω (directionTest b (negativeLaplace f))) ^ 2 ∂μ'.toMeasure) :
    M = M' := by
  obtain ⟨A, hA, ha⟩ := exists_amplitudeForm hi hM
  obtain ⟨B, hB, hb⟩ := exists_amplitudeForm hi' hM'
  have hab : A = B := by
    apply LinearMap.BilinForm.ext_of_isSymm hA hB
    intro b
    rw [ha, hb]
    apply mul_right_cancel₀ hp.ne'
    rw [← amplitude_direction_energy hM b b f hf, ← amplitude_direction_energy hM' b b f hf]
    simpa only [sq] using he b
  funext b c
  rw [← ha, ← hb, hab]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
