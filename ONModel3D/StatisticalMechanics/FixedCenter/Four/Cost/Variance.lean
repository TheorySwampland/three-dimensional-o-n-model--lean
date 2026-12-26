module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Input

/-! Apply the finite sampling inequality to individually centered
observables. Compactness and continuity justify integration of each
finite sum, with arbitrary signs allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {p : ℝ}

def variance (F : T → Ω → ℝ) (S : Finset T) :=
  ∫ σ, ((∑ i ∈ S, F i σ) - ∫ τ, ∑ i ∈ S, F i τ ∂ν)^2 ∂ν

theorem variance_selected (hp : 0 < p) (hp₁ : p ≤ 1/2)
    {F : T → Ω → ℝ} (hF : ∀ i, Continuous (F i)) :
    p^2 * variance ν F univ ≤ ∑ ω : T → Bool, coin p ω * variance ν F (selected ω) := by
  let G (S : Finset T) (σ : Ω) := ((∑ i ∈ S, F i σ) - ∫ τ, ∑ i ∈ S, F i τ ∂ν)^2
  have hG (S : Finset T) : Integrable (G S) ν :=
    (((continuous_finsetSum S (fun i _ => hF i)).sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi (i : T) : Integrable (F i) ν := (hF i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (S : Finset T) (σ : Ω) :
      G S σ = (∑ i ∈ S, (F i σ - ∫ τ, F i τ ∂ν))^2 := by
    unfold G
    rw [integral_finsetSum S (fun i _ => hi i), sum_sub_distrib]
  have hω (ω : T → Bool) (_ : ω ∈ univ) := (hG (selected ω)).const_mul (coin p ω)
  have hh : (∫ σ, p^2 * G univ σ ∂ν) ≤
      ∫ σ, ∑ ω : T → Bool, coin p ω * G (selected ω) σ ∂ν := by
    refine integral_mono ((hG univ).const_mul _) (integrable_finsetSum _ hω) fun σ => ?_
    simp only [he]
    exact Chance.square_le hp hp₁ (fun i => F i σ - ∫ τ, F i τ ∂ν)
  rw [integral_const_mul, integral_finsetSum _ hω] at hh
  simp only [integral_const_mul] at hh
  exact hh

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
