module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Volume

/-! Disjoint measurable pieces subordinate to the actual finite spherical grid. Ties are assigned in the fixed cell order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

variable {n : ℕ}

def tile (i : Fin (Atlas.count n)) :=
  Metric.closedBall (Atlas.number n i).center (4*Atlas.gap n)

def piece (i : Fin (Atlas.count n)) := disjointed tile i

theorem piece_near {i : Fin (Atlas.count n)} {p : Atlas.Space} (h : p ∈ piece i) :
    dist p (Atlas.number n i).center ≤ 4*Atlas.gap n := disjointed_subset tile i h

theorem piece_measurable (i : Fin (Atlas.count n)) : MeasurableSet (piece i) := by
  rw [piece,disjointed_eq_inter_compl]
  have ht (j : Fin (Atlas.count n)) : MeasurableSet (tile j) :=
    Metric.isClosed_closedBall.measurableSet
  exact (ht i).inter (.iInter fun j => .iInter fun _ => (ht j).compl)

theorem piece_disjoint {i j : Fin (Atlas.count n)} (h : i ≠ j) :
    Disjoint (piece i) (piece j) := disjoint_disjointed tile h

theorem piece_cover (hn : 0 < n) (z : Atlas.Space) :
    (⋃ i : Fin (Atlas.count n), chart z ⁻¹' piece i) = Set.univ := by
  unfold piece
  rw [← Set.preimage_iUnion,iUnion_disjointed]
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨i,hi⟩ := Atlas.cover hn (chart_norm z y)
  refine Set.mem_iUnion.mpr ⟨(Atlas.number n).symm i,?_⟩
  rw [tile,(Atlas.number n).apply_symm_apply]
  exact hi

theorem piece_sum (hn : 0 < n) (z : Atlas.Space) {f : Vector → ℝ} (hf : Integrable f) :
    (∑ i : Fin (Atlas.count n), ∫ y in chart z ⁻¹' piece i, f y) = ∫ y, f y := by
  have hd : Pairwise (fun i j : Fin (Atlas.count n) =>
      Disjoint (chart z ⁻¹' piece i) (chart z ⁻¹' piece j)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hy ht => Set.disjoint_left.mp (piece_disjoint h) hy ht
  have he := integral_iUnion_fintype
    (fun i => (chart_continuous z).measurable (piece_measurable i)) hd (fun _ => hf.integrableOn)
  rwa [piece_cover hn,setIntegral_univ,eq_comm] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
