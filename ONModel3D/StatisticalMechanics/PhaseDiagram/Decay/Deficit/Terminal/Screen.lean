module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Subspace

/-! Screening for a basis on complete cells in front of the mirror. The cells may
extend beyond the slab which the report protocol actually reads. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory Report

variable {N : ℕ+}

/-- The number of layers, the overlap constant and the cell multiplicities may
depend on the chosen polynomial degree. Only A controls the width exponent. -/
def WideScreen (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ δ > (0:ℝ), ∃ ε > (0:ℝ), ε ≤ 1 ∧
    ∀ γ > (0:ℝ), ∃ D ≥ (0:ℝ), ∃ η₁ > 0, ∀ d ≥ A,
    ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ c C : ℝ, 0 < c → ∃ r₀ : ℕ,
    Late i j ν η C₀ fun R => ∀ r ≥ r₀,
      ∀ (s w τ : ℝ), 0 < s → s ≤ 1 → 0 < w → w ≤ 1/8 → 0 < τ → τ ≤ 1 →
        ∀ (K m : ℕ) (P : Protocol ↥(slab s w R) K)
          (step : ↥(slab s w R) × Fin m ≃ Fin K), (r:ℝ)^D ≤ m →
          Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C →
          ∀ (p : ℤ) (a b : ℕ), Short P step D R r p a b →
          ∀ (S : Finset Site), S ⊆ front₀ p 0 R R →
          ∀ (I : Type) [Fintype I] (B : ℕ) (vec : I → ↥S → ℝ) (layer : I → Fin B)
            (width side : Fin B → ℝ), (B:ℝ) ≤ d * Real.log r →
            (∀ l, (r:ℝ)^(-A) ≤ width l) → Coarse S R r d ε B I vec layer width side →
      let q := signal i j (slab s w R)
      let μ := ν.toMeasure
      let M := predict i j ν R vec p
      let u := fun (l : ℕ) (v : I) (ξ : Record K) =>
        P.cond q μ l (fun _ => coarse i j ν R vec v) ξ
      ∃ ζ : Record K → SpinConfiguration N → ℝ,
        (∀ ξ σ, ζ ξ σ = 0 ∨ ζ ξ σ = 1) ∧ (∀ ξ, Measurable[past N p] (ζ ξ)) ∧
        (∀ σ, Known b fun ξ => ζ ξ σ) ∧ P.total q μ (fun ξ σ => 1 - ζ ξ σ) ≤ Real.exp (-(r:ℝ)^δ) ∧
        ∀ ξ, ∀ l : ℕ, a ≤ l → l ≤ b → ∀ k : ℕ, 1 ≤ k → k ≤ 4*r →
          P.pair q μ l (fun ξ₁ σ₁ ξ₂ σ₂ => ζ ξ₁ σ₁ * ζ ξ₂ σ₂ *
            |∑ v, (M v σ₁ - u l v ξ) * (M v σ₂ - u l v ξ)| ^ (2*k)) ξ ≤
              (r:ℝ)^((0.53:ℝ) * (2*k))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
