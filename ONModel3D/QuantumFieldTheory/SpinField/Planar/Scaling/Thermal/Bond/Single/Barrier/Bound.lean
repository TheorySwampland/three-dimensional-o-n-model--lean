module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit.UnitBound

/-! Compress the physical panel at fixed tolerance, then use the
exterior cost of the given magnetic cluster law. No uniqueness of
the cluster law or homogeneity of its correlations is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open MeasureTheory Critical Critical.Interaction Filter NonGaussian
open Stress.Fixed Stress.Fixed.Construction.Displacement.Report
open Recovery.Block
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest}

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0) :
    Limit.UnitBound ν hS f := by
  intro u hu ht Q h F b r B hF hA _ hb hl hr hc ε hε
  let a := fun i => reciprocal (u i) (hu i)
  have hv : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have ha := Ratio.tendsto_atBot_of_vanishing hv
  have ho : IsOpen {x : Point 2 | r < radius x} :=
    isOpen_lt continuous_const Collision.radius_continuous
  obtain ⟨hs,hp,hw,hR,K,hK,hk⟩ := physical hν hS hf ho
  obtain ⟨M,hM,hm⟩ := panel hν hl hr (half_pos hε)
  obtain ⟨m,C,hC,ht'⟩ := Compression.uniform hν hp hw hR (zone_compact r) hM
    (by positivity : 0 < ε/2/2/(2*(1:ℝ)+2)) hK
  have hq := Limit.bound hS ha h.1 hs (zone_compact r) (zone_subset hr) hc m hC
    (half_pos (half_pos hε))
  filter_upwards [ht.eventually hm, ha.eventually hk, ha.eventually ht', hq]
    with i hi hi' hi'' hqi
  obtain ⟨Y,hy,hy',he⟩ := hi (hu i)
  obtain ⟨W,_,hW⟩ := hi'' _ hi' Y hy hy'
  have hZ := sample_test ν hS f (a i) hF
  obtain ⟨q,hg,hg'⟩ := he _ hZ (supported ν hS f (hu i) hb hA)
  obtain ⟨p,hp',he'⟩ := hW q hg
  have hG := (Gaussian.smooth_test hg).comp
    (White.Predict.continuous_vector (Recovery.Panel.mass ν (a i)) Y).measurable
  have hH := W.test (noise := White.noise) hp'
  have hz := hqi W p hp'
  have hh := (Limit.score_eq ν.toMeasure hZ hH).trans_le hz
  have hh' := Limit.perturb ν.toMeasure zero_le_one hZ hG hH he' hh
  refine hg'.trans ?_
  exact (add_le_add ((Limit.score_eq ν.toMeasure hZ hG).symm.trans_le hh') le_rfl).trans_eq
    (by rw [add_assoc, add_halves])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
