module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Criterion
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Constant

/-! Image density and the variance estimate for a finite noisy record.
Only first derivatives of the conductances and continuity of the density
are required. There is no uniform lower bound on the conductances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
  [IsProbabilityMeasure μ] {ρ F : (ι → ℝ) → ℝ} {A : ι → (ι → ℝ) → ℝ} {B : ℝ}

theorem centered_mem_closure (d : Density μ ρ)
    (ha : ∀ i, ContDiff ℝ 1 (A i)) (ha' : ∀ i x, 0 < A i x)
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, A i x ≤ C * ρ x)
    {v : Lp ℝ 2 μ} (hv : ∫ x, v x ∂μ = 0) :
    v ∈ (image μ ρ ha).topologicalClosure :=
  d.centered_mem ha (fun _ hf hi h => h.ae_const ha ha' hc hf hi) hv

theorem variance_le (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    (ha : ∀ i, ContDiff ℝ 1 (A i)) (ha' : ∀ i x, 0 < A i x)
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, A i x ≤ C * ρ x)
    (hF : MemLp F 2 μ) (hB : 0 ≤ B)
    (h : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, F x * L ρ A ψ x ∂μ)^2 ≤ B * ∫ x, (L ρ A ψ x)^2 ∂μ) :
    ∫ x, (F x - ∫ y, F y ∂μ)^2 ∂μ ≤ B :=
  Density.variance_of_harmonic ⟨hμ,hρ,hp⟩ ha
    (fun _ hf hi hh => hh.ae_const ha ha' hc hf hi) hF hB h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
