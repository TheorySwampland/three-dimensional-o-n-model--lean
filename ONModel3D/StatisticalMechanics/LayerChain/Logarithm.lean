module

public import ONModel3D.StatisticalMechanics.LayerChain.Law

/-! The chain log density has the same mean under the chain and the original
law. This is the adjacent-row part of center-plane/short.md, formula (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Stack

variable {N : ℕ+} (D : Stack N)

theorem integral_log_density {m n : ℕ} (hmn : m ≤ n) :
    (∫ σ, Real.log (D.density m σ) ∂(D.law n).toMeasure) =
      ∫ σ, Real.log (D.density m σ) ∂D.μ.toMeasure := by
  induction m with
  | zero =>
    let L : C(D.Row,ℝ) :=
      ⟨fun x => Real.log (D.marginal x),D.marginal.continuous.log fun x => (D.marginal_pos x).ne'⟩
    simp only [density_zero]
    exact D.law_row hmn L
  | succ m ih =>
    let J : C(D.Row × D.Row,ℝ) :=
      ⟨fun p => Real.log (D.transition p),
        D.transition.continuous.log fun p => (D.transition_pos p).ne'⟩
    have hs (σ : SpinConfiguration N) :
        Real.log (D.density (m+1) σ) =
          Real.log (D.density m σ) + J (D.row m σ,D.row (m+1) σ) := by
      rw [density_succ,Real.log_mul (D.density_pos m σ).ne' (D.transition_pos _).ne']
      rfl
    have step (ν : ProbabilityMeasure (SpinConfiguration N)) :
        (∫ σ, Real.log (D.density (m+1) σ) ∂ν.toMeasure) =
          (∫ σ, Real.log (D.density m σ) ∂ν.toMeasure) +
            ∫ σ, J (D.row m σ,D.row (m+1) σ) ∂ν.toMeasure := by
      simp only [hs]
      exact integral_add
        (((D.density m).continuous.log fun σ => (D.density_pos m σ).ne').integrable_of_hasCompactSupport
          (.of_compactSpace _))
        ((J.continuous.comp ((D.continuous_row m).prodMk
          (D.continuous_row (m+1)))).integrable_of_hasCompactSupport (.of_compactSpace _))
    rw [step,step D.μ,ih (Nat.le_of_succ_le hmn),D.law_pair (Nat.lt_of_succ_le hmn)]

theorem law_window {Λ : Finset Site} {n : ℕ}
    (hd : DependsOn (⇑(D.density n)) (Λ : Set Site)) (τ : SpinConfiguration N)
    (F : C(Pattern N Λ,ℝ)) :
    (∫ σ, observe F σ ∂(D.law n).toMeasure) =
      ∫ x, F x * D.density n (fillRegion Λ τ x) ∂reference N Λ := by
  let H : C(Pattern N Λ,ℝ) :=
    ⟨fun x => F x * D.density n (fillRegion Λ τ x),
      F.continuous.mul ((D.density n).continuous.comp (continuous_fill Λ τ))⟩
  have he (σ : SpinConfiguration N) : observe F σ * D.density n σ = observe H σ := by
    refine congrArg (observe F σ * ·) (hd ?_)
    intro x hx
    simp [fillRegion,show x ∈ Λ from hx]
  have hz (x : Pattern N Λ) : windowDensity N Λ (0,D.ρ) x = 1 := by
    simp [windowDensity_apply,conditionalDensity,weight]
  rw [integral_law]
  simp only [he]
  rw [integral_windowDensity (resamplesWindow_of_gibbs D.zero Λ) H]
  simp only [hz,mul_one,H,ContinuousMap.coe_mk]

end Stack

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
