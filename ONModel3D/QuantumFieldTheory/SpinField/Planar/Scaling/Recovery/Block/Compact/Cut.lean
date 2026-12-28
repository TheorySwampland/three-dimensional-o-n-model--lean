module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Limit

/-! Uniform product domination for separated observations in the free
state. The inner law is the free law on the doubled neighbourhood.
One exterior law works simultaneously for all remote windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut

open StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω}

theorem exterior (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (A : Finset Site), A ⊆ box (M*n) →
      ∃ θ : ProbabilityMeasure Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => law (box (φ j) \ thick A (2*n))) atTop (𝓝 θ) ∧
      ∀ B : Finset Site, (∀ x ∈ A, ∀ y ∈ B, 4*(n:ℝ) ≤ ‖x-y‖) →
      ResamplesWindow betaChi B θ ∧
      ∀ F : Ω → Ω → ℝ, Continuous F.uncurry → (∀ σ τ, 0 ≤ F σ τ) →
      (∀ τ, DependsOn (fun σ => F σ τ) (A : Set Site)) →
      (∀ σ, DependsOn (F σ) (B : Set Site)) →
      (∫ σ, F σ σ ∂ν.toMeasure) ≤ C *
        ∫ σ, ∫ τ, F σ τ ∂θ.toMeasure ∂(law (thick A (2*n))).toMeasure := by
  obtain ⟨C, hc, hm⟩ := finite ht M
  refine ⟨C, hc, fun n hn A ha => ?_⟩
  obtain ⟨θ, φ, hφ, hθ⟩ := CompactSpace.tendsto_subseq
    (fun r => law (box r \ thick A (2*n)))
  refine ⟨θ, φ, hφ, hθ, fun B hs => ⟨outer_window hφ.tendsto_atTop hθ (outside hn hs), ?_⟩⟩
  intro F hf hp hA hB
  refine pass hν hφ.tendsto_atTop hθ hf ?_
  filter_upwards [eventually_subset_box (thick A (2*n)), eventually_subset_box B] with r hD hb
  exact hm hn ha hs ⟨0, Critical.mem_box_norm.mpr (by simp)⟩ hD hb F hf hp hA hB

theorem dominate (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (A B : Finset Site), A ⊆ box (M*n) →
      (∀ x ∈ A, ∀ y ∈ B, 4*(n:ℝ) ≤ ‖x-y‖) →
      ∃ η θ : ProbabilityMeasure Ω,
      ResamplesWindow betaChi A η ∧ ResamplesWindow betaChi B θ ∧
      ∀ F : Ω → Ω → ℝ, Continuous F.uncurry → (∀ σ τ, 0 ≤ F σ τ) →
      (∀ τ, DependsOn (fun σ => F σ τ) (A : Set Site)) →
      (∀ σ, DependsOn (F σ) (B : Set Site)) →
      (∫ σ, F σ σ ∂ν.toMeasure) ≤ C * ∫ σ, ∫ τ, F σ τ ∂θ.toMeasure ∂η.toMeasure := by
  obtain ⟨C, hc, hm⟩ := exterior hν ht M
  refine ⟨C, hc, fun n hn A B ha hs => ?_⟩
  obtain ⟨θ, _, _, _, h⟩ := hm n hn A ha
  exact ⟨_, θ, inner_window (inside hn), h B hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut
end
