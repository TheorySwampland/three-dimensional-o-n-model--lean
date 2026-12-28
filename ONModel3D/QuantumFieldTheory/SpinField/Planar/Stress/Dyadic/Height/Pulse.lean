module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Small

/-! # A uniform local estimate from the segment dose integrals

The price depends on the chosen number of segments and the ratio of
the block scale to the private height spacing. The lattice resolution,
the offset, and the selected common orientation do not enter it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

open Filter

def LocalDose (ν : Grid.Law) (k : ℕ) (W : Grid.Window) (D m : ℝ)
    (n : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ᶠ ℓ : ℝ in atTop, ∀ {I : Type} [Fintype I] (N : Nets), N.k = k → N.D = D →
    ∀ (r : ℕ) (ω : Nets.Sample) (b : Bool), N.length b = ℓ →
    let L := ⌊m * ℓ⌋₊
    ∀ (j : I → Nets.Label) (A : Finset I) (c v : Site), Panel N r ω b j A c L v →
      ∀ w ∈ cell, ∀ J ∈ pinsets v, ∃ V : List (Finset Site), V.length = n ∧
        incidentGroups N r ω b c L v V ∧ keptDose N W ν r ω b j A c L v w J V C

theorem LocalDose.localEstimate {ν : Grid.Law} {k : ℕ} {W : Grid.Window}
    {D m ξ : ℝ} {n : ℕ} {C : ℝ≥0∞}
    (h : LocalDose ν k W D m n C) (hm : 1 ≤ m) (hD : 0 < D) (hξ : 0 ≤ ξ)
    (hc : price (scaleRadius m D) ^ n * (2 * C) ≤ ENNReal.ofReal (ξ^2)) :
    LocalEstimate ν k W D m ξ := by
  filter_upwards [h] with ℓ hℓ
  intro I _ N hk hN r ω b hb L j A c v p w hw J hJ
  obtain ⟨V,hv,hi,hd⟩ := hℓ N hk hN r ω b hb j A c v p w hw J hJ
  have hp : 0 < N.D := hN.symm ▸ hD
  have hR : 84 * (width L : ℝ) ≤ N.length b * N.D * (scaleRadius m N.D : ℝ) := by
    unfold L
    rw [← hb]
    exact scale_bound N b hm hp
  refine p.smallAt_le hp hi hR hd hξ ?_
  rwa [hv,hN]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
