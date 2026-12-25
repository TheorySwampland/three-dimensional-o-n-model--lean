module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar

/-! Reflection Cauchy–Schwarz for local complex observables of a
reflection-positive state with any number of spin components. The two parallel
mirrors may coincide. The seminorms are written out as integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState IsLocalL2)
open scoped ComplexConjugate

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {A B : Set Site}
  {F G : SpinConfiguration N → ℂ} {k j : ℤ}

theorem complex_split (ν : ProbabilityMeasure (SpinConfiguration N))
    (hF : Continuous F) (hG : Continuous G) :
    (∫ σ, (F σ * conj (G σ)).re ∂ν.toMeasure) = (∫ σ, (F σ).re * (G σ).re ∂ν.toMeasure) +
      ∫ σ, (F σ).im * (G σ).im ∂ν.toMeasure := by
  have hr := (Complex.continuous_re.comp hF).mul (Complex.continuous_re.comp hG)
  have hi := (Complex.continuous_im.comp hF).mul (Complex.continuous_im.comp hG)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  exact integral_add (hr.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem complex_continuous (hF : Continuous F) (n : Normal) (k : ℤ) :
    Continuous (fun σ : SpinConfiguration N => F (σ ∘ n.mirror k)) :=
  hF.comp (continuous_pi fun x => continuous_apply (n.mirror k x))

private theorem parts_local (ν : ProbabilityMeasure (SpinConfiguration N)) (hF : Continuous F)
    (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ) :
    IsLocalL2 ν.toMeasure A (fun σ => (F σ).re) ∧
      IsLocalL2 ν.toMeasure A (fun σ => (F σ).im) := by
  have hr := Complex.continuous_re.comp hF
  have hi := Complex.continuous_im.comp hF
  exact ⟨⟨hr.measurable, hr.memLp_of_hasCompactSupport (.of_compactSpace _),
    fun σ τ h => congrArg Complex.re (hFl σ τ h)⟩,
    ⟨hi.measurable, hi.memLp_of_hasCompactSupport (.of_compactSpace _),
      fun σ τ h => congrArg Complex.im (hFl σ τ h)⟩⟩

theorem complex_nonneg (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal)
    (hA : A.Finite) (hAs : A ⊆ {x | n.ht x ≤ k} ∨ A ⊆ {x | k ≤ n.ht x})
    (hF : Continuous F) (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ) :
    0 ≤ ∫ σ, (F σ * conj (F (σ ∘ n.mirror k))).re ∂ν.toMeasure := by
  obtain ⟨h1, h2⟩ := parts_local ν hF hFl
  rw [complex_split ν hF (complex_continuous hF n k)]
  exact add_nonneg (scalar_nonneg hr n hA hAs h1) (scalar_nonneg hr n hA hAs h2)

/-- Two-plane reflection Cauchy–Schwarz, with each observable paired
across its own near plane. No centering or strict separation is required. -/
theorem complex_sq_le (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal)
    (hk : k ≤ j) (hA : A.Finite) (hAs : A ⊆ {x | n.ht x ≤ k})
    (hB : B.Finite) (hBs : B ⊆ {x | j ≤ n.ht x})
    (hF : Continuous F) (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ)
    (hG : Continuous G) (hGl : ∀ σ τ, Set.EqOn σ τ B → G σ = G τ) :
    (∫ σ, (F σ * conj (G σ)).re ∂ν.toMeasure) ^ 2 ≤
      (∫ σ, (F σ * conj (F (σ ∘ n.mirror k))).re ∂ν.toMeasure) *
        ∫ σ, (G σ * conj (G (σ ∘ n.mirror j))).re ∂ν.toMeasure := by
  obtain ⟨hrF, hiF⟩ := parts_local ν hF hFl
  obtain ⟨hrG, hiG⟩ := parts_local ν hG hGl
  rw [complex_split ν hF hG, complex_split ν hF (complex_continuous hF n k),
    complex_split ν hG (complex_continuous hG n j)]
  exact add_sq_le
    (scalar_nonneg hr n hA (.inl hAs) hrF) (scalar_nonneg hr n hB (.inr hBs) hrG)
    (scalar_nonneg hr n hA (.inl hAs) hiF) (scalar_nonneg hr n hB (.inr hBs) hiG)
    (scalar_sq_le hr n hk hA hAs hB hBs hrF hrG)
    (scalar_sq_le hr n hk hA hAs hB hBs hiF hiG)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection
end
