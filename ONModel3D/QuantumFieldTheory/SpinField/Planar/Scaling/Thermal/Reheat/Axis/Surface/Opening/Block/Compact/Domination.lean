module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact.Cut

/-! At each temperature pass the cut estimate to a limit of
free laws outside the hole. Neither the domination constant nor
the size of either observed region depends on this limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact

open StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν θ η : ProbabilityMeasure Ω} {D B : Finset Site}
    {F : Ω → Ω → ℝ} {φ : ℕ → ℕ}
variable {β : ℝ}
open Recovery.Block.Compact.Cut (thick two_laws inside outside)

theorem inner_window (h : neighborhood B ⊆ D) : ResamplesWindow β B (cutLaw β D) :=
  fun G => integral_resample_of_interior _ h _ _ (observe G)

theorem outer_window (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (fun j => cutLaw β (box (φ j) \ D)) atTop (𝓝 θ))
    (hd : Disjoint (neighborhood B) D) : ResamplesWindow β B θ := by
  have hu : ∀ᶠ j in atTop, ResamplesWindow β B (cutLaw β (box (φ j) \ D)) := by
    filter_upwards [hφ.eventually (eventually_subset_box (neighborhood B))] with j hj
    exact inner_window (fun _ h => Finset.mem_sdiff.mpr ⟨hj h, Finset.disjoint_left.mp hd h⟩)
  have hc (G : C(Ω, ℝ)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto θ).comp ht
  intro G
  exact tendsto_nhds_unique ((hc (observe G)).congr' (hu.mono fun _ h => h G))
    (hc ⟨_, continuous_resample _ _ _⟩)

theorem pass (hν : IsFreeBoundaryState β ν) (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (fun j => cutLaw β (box (φ j) \ D)) atTop (𝓝 θ))
    (hc : Continuous F.uncurry) {C : ℝ}
    (h : ∀ᶠ r in atTop, (∫ σ, F σ σ ∂(cutLaw β (box r)).toMeasure) ≤
      C * ∫ σ, ∫ τ, F σ τ ∂(cutLaw β (box r \ D)).toMeasure ∂η.toMeasure) :
    (∫ σ, F σ σ ∂ν.toMeasure) ≤ C * ∫ σ, ∫ τ, F σ τ ∂θ.toMeasure ∂η.toMeasure := by
  have hl : Tendsto (fun j => cutLaw β (box (φ j))) atTop (𝓝 ν) :=
    ((isFreeBoundaryState_iff_tendsto _ _ (fun _ => Stress.Fixed.exterior 0)).mp hν).comp hφ
  let G : C(Ω, ℝ) := ⟨fun σ => F σ σ, hc.comp (continuous_id.prodMk continuous_id)⟩
  exact le_of_tendsto_of_tendsto
    (((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto ν).comp hl)
    ((two_laws ht η hc).const_mul C) (hφ.eventually h)

theorem dominate (ht : Current.BoundedTwist) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (β : ℝ), Detect.Coupling β → ∀ ν : ProbabilityMeasure Ω,
      IsFreeBoundaryState β ν → ∀ (n : ℕ), 1 ≤ n → ∀ (A B : Finset Site), A ⊆ box (M*n) →
      (∀ x ∈ A, ∀ y ∈ B, 4*(n:ℝ) ≤ ‖x-y‖) →
      ∃ η θ : ProbabilityMeasure Ω,
      ResamplesWindow β A η ∧ ResamplesWindow β B θ ∧
      ∀ F : Ω → Ω → ℝ, Continuous F.uncurry → (∀ σ τ, 0 ≤ F σ τ) →
      (∀ τ, DependsOn (fun σ => F σ τ) (A : Set Site)) →
      (∀ σ, DependsOn (F σ) (B : Set Site)) →
      (∫ σ, F σ σ ∂ν.toMeasure) ≤ C * ∫ σ, ∫ τ, F σ τ ∂θ.toMeasure ∂η.toMeasure := by
  obtain ⟨C,hC,hm⟩ := marginal_bound ht M
  refine ⟨C,hC,fun β hβ ν hν n hn A B ha hs => ?_⟩
  obtain ⟨θ,φ,hφ,hθ⟩ := CompactSpace.tendsto_subseq
    (fun r => cutLaw β (box r \ thick A (2*n)))
  refine ⟨cutLaw β (thick A (2*n)),θ,inner_window (inside hn),
    outer_window hφ.tendsto_atTop hθ (outside hn hs),?_⟩
  intro F hf hp hA hB
  refine pass hν hφ.tendsto_atTop hθ hf ?_
  filter_upwards [eventually_subset_box (thick A (2*n)),eventually_subset_box B] with r hD hb
  have hi := (subset_neighborhood A).trans (inside hn)
  have ho : B ⊆ box r \ thick A (2*n) := fun y hy => Finset.mem_sdiff.mpr
    ⟨hb hy,Finset.disjoint_left.mp (outside hn hs) (subset_neighborhood B hy)⟩
  let o : ↥(box r) := ⟨0,Critical.mem_box_norm.mpr (by simp)⟩
  exact compare o hD hi ho (hm β hβ hn ha hs o) hf hp hA hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact
