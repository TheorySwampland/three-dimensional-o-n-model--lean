module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Reflection of local complex observables

The two mirrors in the step from (4) to (5) of the dipole estimate may
coincide. Each mirror is indexed by twice its coordinate, so both site
and bond reflections are available.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)
open scoped ComplexConjugate

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B : Set Site}
  {F G : SpinConfiguration 2 → ℂ} {k j : ℤ}

/-- The real inner product of two complex-valued observables. -/
def realPair (ν : ProbabilityMeasure (SpinConfiguration 2)) (F G : SpinConfiguration 2 → ℂ) :
    ℝ := ∫ σ, (F σ * conj (G σ)).re ∂ν.toMeasure

/-- Squared reflected seminorm at the plane of equation `2 * x i = k`. -/
def mirrorPair (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 3) (k : ℤ)
    (F : SpinConfiguration 2 → ℂ) : ℝ :=
  realPair ν F (fun σ => F (σ ∘ (Normal.axis i).mirror k))

theorem realPair_comm (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F G : SpinConfiguration 2 → ℂ) : realPair ν F G = realPair ν G F := by
  apply integral_congr_ae
  filter_upwards with σ
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  rw [mul_comm (F σ).re, mul_comm (F σ).im]

private theorem realPair_split (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hF : Continuous F) (hG : Continuous G) :
    realPair ν F G = (∫ σ, (F σ).re * (G σ).re ∂ν.toMeasure) +
      ∫ σ, (F σ).im * (G σ).im ∂ν.toMeasure := by
  have hr := (Complex.continuous_re.comp hF).mul (Complex.continuous_re.comp hG)
  have hi := (Complex.continuous_im.comp hF).mul (Complex.continuous_im.comp hG)
  simp only [realPair, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  exact integral_add (hr.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi.integrable_of_hasCompactSupport (.of_compactSpace _))

private theorem mirror_continuous (hF : Continuous F) (i : Fin 3) (k : ℤ) :
    Continuous (fun σ : SpinConfiguration 2 => F (σ ∘ (Normal.axis i).mirror k)) :=
  hF.comp (continuous_pi fun x => continuous_apply ((Normal.axis i).mirror k x))

private theorem parts_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (hF : Continuous F)
    (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ) :
    IsLocalL2 ν.toMeasure A (fun σ => (F σ).re) ∧
      IsLocalL2 ν.toMeasure A (fun σ => (F σ).im) := by
  have hr := Complex.continuous_re.comp hF
  have hi := Complex.continuous_im.comp hF
  exact ⟨⟨hr.measurable, hr.memLp_of_hasCompactSupport (.of_compactSpace _),
    fun σ τ h => congrArg Complex.re (hFl σ τ h)⟩,
    ⟨hi.measurable, hi.memLp_of_hasCompactSupport (.of_compactSpace _),
      fun σ τ h => congrArg Complex.im (hFl σ τ h)⟩⟩

private theorem mirrorPair_nonneg (hν : IsFreeBoundaryState β ν) (i : Fin 3)
    (hA : A.Finite) (hAs : A ⊆ {x | 2 * x i ≤ k} ∨ A ⊆ {x | k ≤ 2 * x i})
    (hF : Continuous F) (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ) :
    0 ≤ mirrorPair ν i k F := by
  obtain ⟨hr, hi⟩ := parts_local ν hF hFl
  have hp := (Threshold.reflected hν).1
  rw [mirrorPair, realPair_split ν hF (mirror_continuous hF i k)]
  exact add_nonneg (Reflection.scalar_nonneg hp (Normal.axis i) hA hAs hr)
    (Reflection.scalar_nonneg hp (Normal.axis i) hA hAs hi)

theorem mirrorPair_nonneg_left (hν : IsFreeBoundaryState β ν) (i : Fin 3)
    (hA : A.Finite) (hAs : A ⊆ {x | 2 * x i ≤ k}) (hF : Continuous F)
    (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ) : 0 ≤ mirrorPair ν i k F :=
  mirrorPair_nonneg hν i hA (.inl hAs) hF hFl

theorem mirrorPair_nonneg_right (hν : IsFreeBoundaryState β ν) (i : Fin 3)
    (hB : B.Finite) (hBs : B ⊆ {x | j ≤ 2 * x i}) (hG : Continuous G)
    (hGl : ∀ σ τ, Set.EqOn σ τ B → G σ = G τ) : 0 ≤ mirrorPair ν i j G :=
  mirrorPair_nonneg hν i hB (.inr hBs) hG hGl

/-- Two-plane reflection Cauchy–Schwarz, with each observable paired
across its own near plane. No centering or strict separation is required. -/
theorem reflection_sq_le (hν : IsFreeBoundaryState β ν) (i : Fin 3) {k j : ℤ}
    (hk : k ≤ j) {A B : Set Site} {F G : SpinConfiguration 2 → ℂ}
    (hA : A.Finite) (hAs : A ⊆ {x | 2 * x i ≤ k})
    (hB : B.Finite) (hBs : B ⊆ {x | j ≤ 2 * x i})
    (hF : Continuous F) (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ)
    (hG : Continuous G) (hGl : ∀ σ τ, Set.EqOn σ τ B → G σ = G τ) :
    realPair ν F G ^ 2 ≤ mirrorPair ν i k F * mirrorPair ν i j G := by
  obtain ⟨hrF, hiF⟩ := parts_local ν hF hFl
  obtain ⟨hrG, hiG⟩ := parts_local ν hG hGl
  have hp := (Threshold.reflected hν).1
  let n := Normal.axis i
  rw [realPair_split ν hF hG, mirrorPair, mirrorPair,
    realPair_split ν hF (mirror_continuous hF i k),
    realPair_split ν hG (mirror_continuous hG i j)]
  exact Reflection.add_sq_le
    (Reflection.scalar_nonneg hp n hA (.inl hAs) hrF)
    (Reflection.scalar_nonneg hp n hB (.inr hBs) hrG)
    (Reflection.scalar_nonneg hp n hA (.inl hAs) hiF)
    (Reflection.scalar_nonneg hp n hB (.inr hBs) hiG)
    (Reflection.scalar_sq_le hp n hk hA hAs hB hBs hrF hrG)
    (Reflection.scalar_sq_le hp n hk hA hAs hB hBs hiF hiG)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
end
