module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Thin

/-! Compress every bounded white panel in the given compact set
with one dimension and coefficient bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open White.Predict (Coord vector)
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2
open White (Index signal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Recovery.Compression (Grid)

variable {K m : ℕ} {a t : Spacing} {U : Set (Point 2)} {Y : Ramp.Panel}
    {ν : ProbabilityMeasure Ω} {H M B T d : ℝ}

/-- Choose the number of magnetic coordinates before the mesh, the
support, the allocation of precision and the test on the panel. The
retained sample uses exactly the sites of the original panel. -/
theorem uniform (hν : IsFreeBoundaryState betaChi ν)
    (hp : White.Price ν) (hw : White.Weak ν) (hr : White.Rows ν)
    (hu : IsCompact U) (hM : 0 < M) (hd : 0 < d) (hB : 0 < B) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ a : Spacing in atBot,
      ∀ t : Spacing, Critical.amplitude ν (meshRadius a) ≤ B * a.val ^ 3 * t.val →
      ∀ Y : Ramp.Panel, (Y.support : Set Site) ⊆ location a ⁻¹' U →
        (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M) →
        ∃ W : Prediction.Sample U a t C m, W.sites = Y.support ∧
          ∀ q : Gaussian.Table (Coord Y) → ℝ, Test q 1 →
            ∃ f : Gaussian.Table (Fin m) → ℝ, Test f 1 ∧
              (∫ σ, |Gaussian.smooth q (vector (Recovery.Panel.mass ν a) Y σ) -
                W.value White.noise f σ| ∂ν.toMeasure) ≤ d := by
  obtain ⟨K,hK,hc⟩ := cover hu
  have hT := intensity_pos hK hM
  obtain ⟨m,H,hH,hG⟩ := Recovery.Compression.fit hp hw hr hT hd
  refine ⟨m, intensity K M * Real.sqrt (27*H) * B, by positivity, ?_⟩
  filter_upwards [(radius_grows hK).eventually hG] with a ha t hb Y hy hy'
  have h : Y.support ⊆ box (width K a) := Finset.coe_subset.mp (hy.trans (hc a))
  obtain ⟨G,hg⟩ := ha (Set.range (embed hK h))
  obtain ⟨W,hW,hW'⟩ := sample hν hT hH hK h hy t hb G
  exact ⟨W, hW, fun _ hq => thin hν hK h hM hy' G hg W hW' hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression
end
