module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Complex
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

private theorem mirrorPair_nonneg (hν : IsFreeBoundaryState β ν) (i : Fin 3)
    (hA : A.Finite) (hAs : A ⊆ {x | 2 * x i ≤ k} ∨ A ⊆ {x | k ≤ 2 * x i})
    (hF : Continuous F) (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ) :
    0 ≤ mirrorPair ν i k F :=
  Reflection.complex_nonneg (Threshold.reflected hν).1 (Normal.axis i) hA hAs hF hFl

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
    realPair ν F G ^ 2 ≤ mirrorPair ν i k F * mirrorPair ν i j G :=
  Reflection.complex_sq_le (Threshold.reflected hν).1 (Normal.axis i) hk hA hAs hB hBs
    hF hFl hG hGl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
end
