module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Comparison

/-! Even after restricting to a fixed measurable region, the numerical discrepancy of the two hard cutoffs is bounded by the original sum of thin shell integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical.Atlas (chart north unit unit_pos unit_le pole_dist chart_dist)
open Selection.Letter.Period.Magnetic.Insertion (band band_measurable)
local notation "ρ" => QFTInfra.Foundation.radius
open Stress.Geometry (continuous_radius radius_smul)
open UniqueCFT.Rigidity.Profile (Vector)
open Filter MeasureTheory
open scoped Classical Topology

variable {x y : Vector} {t : ℝ}

variable {ι : Type} [Fintype ι] (p : ι → Vector) (d : ι → ℝ)
    {f : Vector → ℝ} (hd : ∀ i, 0 < d i) (hf : ∀ i, Negligible (p i) f)
local notation "flat" => Selection.Letter.Period.Magnetic.Insertion.hard

include hd hf in
theorem hard_small_on (hm : Measurable f) (Ω : Set Vector) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), IntegrableOn (fun y => hard p d t f y - flat p d t f y) Ω) ∧
    Tendsto (fun t => ∫ y in Ω, (hard p d t f y - flat p d t f y)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨hi,ht⟩ := cover_small p d hd hf
  have hs := (hard_small p d hd hf hm).1
  refine ⟨hs.mono fun _ h => h.integrableOn,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hs,hi] with t h h'
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral h.norm (.of_forall fun _ => norm_nonneg _)).trans
    (integral_mono h.norm h' (cover_bound p d t f)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
