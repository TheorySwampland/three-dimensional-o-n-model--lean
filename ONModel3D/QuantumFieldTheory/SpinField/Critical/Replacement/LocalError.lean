module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Magnetization

/-! The finite observation error of continuity/resample.md (5) is
nonnegative and its expectation vanishes on every controlled law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

theorem plusMag_nonneg (u : Spin N) (hβ : 0 ≤ β) (Λ : Finset Site) (σ : SpinConfiguration N)
    (x : Site) : 0 ≤ plusMag u β Λ σ x := by
  by_cases hx : x ∈ Λ
  · have h := abs_sign_sub_free hβ u σ (Finset.singleton_subset_iff.mpr hx)
      (fun _ => 0) (fun _ _ _ => rfl) (B := 1) (fun _ => by norm_num)
    rw [Finset.sum_singleton] at h
    linarith only [(abs_nonneg _).trans h]
  · rw [plusMag_out u β σ hx]
    exact zero_le_one

theorem Controlled.tendsto_sum_plusMag (hν : Controlled β ν) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (u : Spin N) (T : Finset Site) :
    Tendsto (fun Λ => ∫ σ, ∑ x ∈ T, plusMag u β Λ σ x ∂ν.toMeasure) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum T (f := fun x Λ => ∫ σ, plusMag u β Λ σ x ∂ν.toMeasure)
    (a := fun _ => (0:ℝ)) (fun x _ => hν.tendsto_plusMag hβ hm u x)
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' (Eventually.of_forall fun Λ => ?_)
  exact (integral_finsetSum T (fun x _ =>
    (continuous_plusMag u β Λ x).integrable_of_hasCompactSupport (.of_compactSpace _))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
