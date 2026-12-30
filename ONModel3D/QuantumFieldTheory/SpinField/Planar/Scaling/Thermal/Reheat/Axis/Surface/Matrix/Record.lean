module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Full finite-volume angular records for a row. The frozen
spin outside the box contributes no entropy at any digit depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Plane (Bit data layer word stage block block_mono mem_block block_empty converges)
open UniqueCFT.Entropy
open scoped Topology

variable (β : ℝ) (n : ℕ)

def record := Equator.Plane.profile (data (sample β n)) (layer n)

theorem outside : ∀ᵐ z ∂(data (sample β n)).toMeasure,
    ∀ i : Bit, i.1 ∉ layer n → z i = word XY.aligned i := by
  rw [data,sample,XY.freeLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  apply ae_all_iff.mpr
  intro i
  by_cases hi : i.1 ∈ layer n
  · exact .of_forall fun _ h => (h hi).elim
  simp only [hi,not_false_eq_true,true_implies]
  have h : MeasurableSet {z : Bit → Bool | z i = word XY.aligned i} :=
    (measurable_pi_apply i) (measurableSet_singleton _)
  rw [ae_map_iff Equator.Plane.measurable_word.aemeasurable h,
    ae_map_iff (p := fun σ => word σ i = word XY.aligned i)
      (continuous_fill (box n) XY.aligned).measurable.aemeasurable (Equator.Plane.measurable_word h)]
  exact .of_forall fun η =>
    by rw [word,fillRegion,dite_eq_right (mt Equator.Plane.Weight.member.mp hi),word]

theorem sampled : Equator.Plane.Tail.Bound (data (sample β n)) β := by
  intro i U
  by_cases hi : i.1 ∈ layer n
  · have hh : Equator.Plane.Bit.Pair (data (sample β n)) i (Equator.Plane.Weight.price β i.2) :=
      (Equator.Plane.Weight.cube β (Equator.Plane.Weight.member.mpr hi)).pair
    exact hh.finite
      (Equator.Plane.Weight.price_nonneg _ _) _
  have he := (outside β n).mono fun _ hz => hz i hi
  exact (Equator.Plane.Bit.frozen he U).trans
    (mul_nonneg (by norm_num) (Equator.Plane.Weight.price_nonneg _ _))

theorem tendsto_stage (Z A : Finset Sweep.Site) :
    Tendsto (fun k => stage (data (sample β n)) (layer n) k Z A) atTop (𝓝 (record β n Z A)) :=
  converges (sampled β n) _ Z A

theorem record_law : Partition.Law (layer n) (record β n) :=
  (converges (sampled β n) _).law

theorem frozen (s : Finset Bit) :
    Tendsto (fun m => finiteEntropy (data (sample β n)) (block m (layer n)) s) atTop
      (𝓝 (regionEntropy (data (sample β n)) s)) := by
  refine ((tendsto_finiteEntropy _ s).comp (Equator.Plane.Limit.exhaust (layer n))).congr' ?_
  refine .of_forall fun m => Equator.Plane.Limit.frozen_entropy (z := word XY.aligned)
    (block_mono (le_refl m) Finset.subset_union_right) ?_ _
  filter_upwards [outside β n] with σ hσ i hi
  apply hσ
  exact fun hx => (Finset.mem_sdiff.mp hi).2
    (mem_block.mpr ⟨hx,(mem_block.mp (Finset.mem_sdiff.mp hi).1).2⟩)

theorem truncation {A : Finset Sweep.Site} (ha : A ⊆ layer n) (k : ℕ) :
    |record β n ∅ A - regionEntropy (data (sample β n)) (block k A)| ≤
      Equator.Plane.Tail.quota β A k := by
  refine le_of_tendsto (((tendsto_stage β n ∅ A).sub (frozen β n (block k A))).abs) ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  have hh := (sampled β n).truncate (Finset.empty_subset _)
    (show A ⊆ layer n \ ∅ by simpa using ha) hm
  rw [block_empty,Pinned.profile_unpinned _ (block_mono hm ha)] at hh
  simpa only [Equator.Plane.Tail.quota,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
