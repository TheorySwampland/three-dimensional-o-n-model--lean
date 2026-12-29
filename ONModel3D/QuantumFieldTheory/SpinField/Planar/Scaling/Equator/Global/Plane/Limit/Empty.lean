module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Region

/-! # The record with no pinned sites

Keep a fixed number of digits in the observed region while exhausting
the outside digits. The uniform bound on discarded digits survives
this limit, including when the tested set is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy
open StatisticalMechanics
open NonGaussian (betaChi)

theorem Limit.empty (n : ℕ) {A : Finset Sweep.Site} (ha : A ⊆ layer n) (k : ℕ) :
    |record n ∅ A - regionEntropy (data (sample n)) (block k A)| ≤ Tail.quota betaChi A k := by
  refine le_of_tendsto (((tendsto_stage n ∅ A).sub (sampled n (block k A))).abs) ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  have hh := (Tail.sampled n).truncate (Finset.empty_subset _)
    (show A ⊆ layer n \ ∅ by simpa using ha) hm
  rw [block_empty,Pinned.profile_unpinned _ (block_mono hm ha)] at hh
  simpa only [Tail.quota,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane
end
