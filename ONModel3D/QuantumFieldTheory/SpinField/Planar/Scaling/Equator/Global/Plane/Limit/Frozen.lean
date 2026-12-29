module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Record

/-! A deterministic exterior leaves finite square-root reductions unchanged, entry by entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Limit

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open StatisticalMechanics

variable {μ : ProbabilityMeasure (Bit → Bool)} {T V : Finset Bit}
    {z : Bit → Bool}

theorem frozen_reduction (ht : T ⊆ V)
    (h : ∀ᵐ σ ∂μ.toMeasure, ∀ i ∈ V \ T, σ i = z i) (s : Finset Bit) :
    reduction μ s V = reduction μ s T := by
  let p := readPattern (V \ T) z
  have hp : ∀ᵐ σ ∂μ.toMeasure, σ ∈ cylinder p :=
    h.mono fun _ hσ => funext fun i => hσ _ i.property
  have he (D : Set (Bit → Bool)) :
      μ.toMeasure.real (D ∩ cylinder p) = μ.toMeasure.real D := by
    apply measureReal_congr
    filter_upwards [hp] with σ hσ
    exact ⟨And.left,fun hd => ⟨hd,hσ⟩⟩
  have hz (D : Set (Bit → Bool)) (w : UniqueCFT.Entropy.Pattern (V \ T)) (hw : w ≠ p) :
      μ.toMeasure.real (D ∩ cylinder w) = 0 := by
    rw [← MeasureTheory.measureReal_empty (μ := μ.toMeasure)]
    apply measureReal_congr
    filter_upwards [hp] with σ hσ
    exact ⟨fun hd => (hw (Eq.trans (Eq.symm hd.2) hσ)).elim,fun h => h.elim⟩
  ext x y
  rw [reduction_split μ disjoint_sdiff_self_right (Finset.union_sdiff_of_subset ht),
    reduction_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _) ?_,he,he]
  intro w _ hw
  rw [hz _ w hw,sqrt_zero,zero_mul]

theorem frozen_entropy (ht : T ⊆ V)
    (h : ∀ᵐ σ ∂μ.toMeasure, ∀ i ∈ V \ T, σ i = z i) (s : Finset Bit) :
    finiteEntropy μ V s = finiteEntropy μ T s := by
  rw [finiteEntropy,finiteEntropy]
  refine congrArg UniqueCFT.Entropy.entropy (frozen_reduction (z := z)
    (sdiff_le_sdiff_right ht) ?_ s)
  filter_upwards [h] with σ hσ i hi
  exact hσ _ (by grind)

theorem eventually_layer (A : Finset Sweep.Site) : ∀ᶠ n in atTop, A ⊆ layer n := by
  filter_upwards [eventually_subset_box (A.image place)] with n hn x hx
  exact Weight.member.mp (hn (Finset.mem_image_of_mem place hx))

theorem exhaust (A : Finset Sweep.Site) :
    Tendsto (fun m => block m (layer m ∪ A)) atTop atTop := by
  refine tendsto_atTop.mpr fun T => ?_
  change ∀ᶠ m in atTop, ∀ i ∈ T, i ∈ block m (layer m ∪ A)
  refine (eventually_all_finset T).mpr fun i _ => ?_
  filter_upwards [eventually_layer {i.1},eventually_gt_atTop i.2] with m hm hm'
  exact mem_block.mpr ⟨Finset.mem_union_left _ (hm (Finset.mem_singleton_self _)),hm'⟩

theorem sampled (n : ℕ) (s : Finset Bit) :
    Tendsto (fun m => finiteEntropy (data (sample n)) (block m (layer n)) s) atTop
      (𝓝 (regionEntropy (data (sample n)) s)) := by
  refine ((tendsto_finiteEntropy _ s).comp (exhaust (layer n))).congr' ?_
  refine .of_forall fun m => frozen_entropy (z := word PhaseDiagram.XY.aligned)
    (block_mono (le_refl m) Finset.subset_union_right) ?_ _
  filter_upwards [Weight.outside n] with σ hσ i hi
  apply hσ
  exact fun hx => (Finset.mem_sdiff.mp hi).2
    (mem_block.mpr ⟨hx,(mem_block.mp (Finset.mem_sdiff.mp hi).1).2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Limit
end
