module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Rect

/-! Specialization to every admissible set of pinned tiles in the free reference cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open NonGaussian (betaChi boxSum)
open Block (width center)

variable {μ : Grid.Law} {M ε : ℝ}

theorem block_bill (hμ : IsFreeBoundaryState betaChi μ) (hu : Envelope μ M)
    (hm : 0 < M) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ L : ℕ in atTop, ∀ (c v : Site) (J : Finset Site),
      J ∈ Block.pinsets v → ∀ {K : Type} [Fintype K] (x : K → Site)
        (b : K → ℝ) (m : K → K → Bool),
      (∀ k, x k ∈ move (center c L v) (box (7 * width L))) →
      Twice x → (∀ k, 0 ≤ b k) → (∀ k, b k ^ 2 ≤ M / boxSum μ (width L)) →
      (∀ k l, x k ∉ Block.region c L J → m k l = true →
        Near (Block.region c L J) (u * width L) (x k) (x l)) →
      bill (Block.law (center c L v) (5 * width L)) (Block.region c L J) x b m ≤ ε := by
  obtain ⟨u,hu',hh⟩ := local_bill hμ hu hm he
  refine ⟨u,hu',?_⟩
  have ht : Tendsto width atTop atTop :=
    tendsto_atTop_mono (f := fun L : ℕ => L) (fun L => by unfold width; omega) tendsto_id
  filter_upwards [ht.eventually hh] with L hL
  intro c v J hJ K _ x b m hx hn hb hq hd
  let y := center c L v
  have hv : move y (box (20 * width L)) ⊆ move y (box (4 * (5 * width L))) := by
    rw [← mul_assoc]
    exact Finset.Subset.refl _
  exact hL y _ _ hv (Block.pinsets_rect c L hJ) (exterior 0) x b m hx hn hb hq hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
