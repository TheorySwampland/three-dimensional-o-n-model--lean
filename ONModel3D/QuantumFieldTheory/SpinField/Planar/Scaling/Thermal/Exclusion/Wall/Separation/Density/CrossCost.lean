module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.WallError

/-! Conditioning on the rim transfers the local discrepancy to the
law weighted by an insertion in the complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)

variable {X Y Z G H : Reading} {D A B : Set Site} {T : Finset Site} {C ε : ℝ}

theorem integrable_product (hz : Integrable Z vacuum) (hg : Valid G) :
    Integrable (fun σ => Z σ * G σ) vacuum :=
  hz.mul_bdd hg.1.aestronglyMeasurable (c := 1)
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hg.abs σ))

private theorem weighted_gap (hz : Integrable Z vacuum) (hn : ∀ σ, 0 ≤ Z σ)
    (hg : Valid G) (hh : Valid H) :
    |(∫ σ, Z σ * G σ ∂vacuum) - ∫ σ, Z σ * H σ ∂vacuum| ≤
      ∫ σ, Z σ * |G σ - H σ| ∂vacuum := by
  rw [← integral_sub (integrable_product hz hg) (integrable_product hz hh)]
  refine abs_integral_le_integral_abs.trans_eq ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [← mul_sub,abs_mul,abs_of_nonneg (hn σ)]

theorem Cost.outside (h : Cost T G H ε) (hg : Valid G) (hh : Valid H)
    (hG : DependsOn G A) (hH : DependsOn H A) (he : A ∩ B ⊆ T)
    (hr : Resets B T) (hZ : DependsOn Z B) (hm : Measurable Z)
    (hz : Integrable Z vacuum) (hn : ∀ σ, 0 ≤ Z σ)
    (hc : 0 ≤ C) (hb : PatchBound Z T C) :
    |(∫ σ, Z σ * G σ ∂vacuum) - ∫ σ, Z σ * H σ ∂vacuum| ≤ Real.sqrt (C * (2*ε)) := by
  have hu := predictOld_valid T hg
  have hv := predictOld_valid T hh
  have hu' := predictOld_on T G
  have hv' := predictOld_on T H
  rw [hr.pair he hm hg.1 hZ hG (integrable_product hz hg),
      hr.pair he hm hh.1 hZ hH (integrable_product hz hh)]
  refine (weighted_gap hz hn hu hv).trans ?_
  exact Real.le_sqrt_of_sq_le ((hb _ (hu.gap hv) (gap_on hu' hv')).trans
    (mul_le_mul_of_nonneg_left ((h.predict hg hh).loss hu hv hu' hv') hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
