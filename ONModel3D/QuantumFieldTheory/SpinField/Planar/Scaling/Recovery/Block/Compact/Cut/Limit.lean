module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Finite
public import ONModel3D.StatisticalMechanics.Window

/-! Weak limits of the exterior laws with a fixed hole. The same
subsequence works for every test and every finite exterior support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut

open StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν θ η : ProbabilityMeasure Ω} {D B : Finset Site}
    {F : Ω → Ω → ℝ} {φ : ℕ → ℕ}

theorem inner_window (h : neighborhood B ⊆ D) : ResamplesWindow betaChi B (law D) :=
  fun G => integral_resample_of_interior _ h _ _ (observe G)

theorem outer_window (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (fun j => law (box (φ j) \ D)) atTop (𝓝 θ))
    (hd : Disjoint (neighborhood B) D) : ResamplesWindow betaChi B θ := by
  have hu : ∀ᶠ j in atTop, ResamplesWindow betaChi B (law (box (φ j) \ D)) := by
    filter_upwards [hφ.eventually (eventually_subset_box (neighborhood B))] with j hj
    exact inner_window (fun _ h => Finset.mem_sdiff.mpr ⟨hj h, Finset.disjoint_left.mp hd h⟩)
  have hc (G : C(Ω, ℝ)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto θ).comp ht
  intro G
  exact tendsto_nhds_unique ((hc (observe G)).congr' (hu.mono fun _ h => h G))
    (hc ⟨_, continuous_resample _ _ _⟩)

theorem two_laws {u : ℕ → ProbabilityMeasure Ω} (ht : Tendsto u atTop (𝓝 θ))
    (η : ProbabilityMeasure Ω) (hc : Continuous F.uncurry) :
    Tendsto (fun j => ∫ σ, ∫ τ, F σ τ ∂(u j).toMeasure ∂η.toMeasure) atTop
      (𝓝 (∫ σ, ∫ τ, F σ τ ∂θ.toMeasure ∂η.toMeasure)) := by
  let G : C(ProbabilityMeasure Ω × Ω, ℝ) :=
    ⟨fun p => ∫ τ, F p.2 τ ∂p.1.toMeasure, continuous_iff_continuousAt.mpr fun p =>
      tendsto_integral_joint continuous_snd.continuousAt continuous_fst.continuousAt
        ⟨F.uncurry,hc⟩⟩
  exact tendsto_integral_joint ht tendsto_const_nhds G

theorem pass (hν : IsFreeBoundaryState betaChi ν) (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (fun j => law (box (φ j) \ D)) atTop (𝓝 θ))
    (hc : Continuous F.uncurry) {C : ℝ}
    (h : ∀ᶠ r in atTop, (∫ σ, F σ σ ∂(law (box r)).toMeasure) ≤
      C * ∫ σ, ∫ τ, F σ τ ∂(law (box r \ D)).toMeasure ∂η.toMeasure) :
    (∫ σ, F σ σ ∂ν.toMeasure) ≤ C * ∫ σ, ∫ τ, F σ τ ∂θ.toMeasure ∂η.toMeasure := by
  have hl : Tendsto (fun j => law (box (φ j))) atTop (𝓝 ν) :=
    ((isFreeBoundaryState_iff_tendsto _ _ (fun _ => Stress.Fixed.exterior 0)).mp hν).comp hφ
  let G : C(Ω, ℝ) := ⟨fun σ => F σ σ, hc.comp (continuous_id.prodMk continuous_id)⟩
  exact le_of_tendsto_of_tendsto
    (((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto ν).comp hl)
    ((two_laws ht η hc).const_mul C) (hφ.eventually h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut
end
