module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Infinite

/-! Expansion of the lattice moments on all ordered tuples, including
repeated sites. The summable majorant also works for signed tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh

open Critical MeasureTheory Filter StatisticalMechanics.PhaseDiagram

/-- The first spin coordinate is used in every slot. -/
def latticeCumulant (ν : ProbabilityMeasure (SpinConfiguration 2)) (x : Fin 4 → Site) : ℝ :=
  (∫ σ, ∏ i, (σ (x i)).val 0 ∂ν.toMeasure) -
    wickSum (fun i j => ∫ σ, (σ (x i)).val 0 * (σ (x j)).val 0 ∂ν.toMeasure)

theorem latticeCumulant_nonpos_of_four_le {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (h : ∀ a b c d : Site,
      (∫ σ, (σ a).val 0 * (σ b).val 0 * (σ c).val 0 * (σ d).val 0 ∂ν.toMeasure) ≤
        (∫ σ, (σ a).val 0 * (σ b).val 0 ∂ν.toMeasure) *
          (∫ σ, (σ c).val 0 * (σ d).val 0 ∂ν.toMeasure) +
        (∫ σ, (σ a).val 0 * (σ c).val 0 ∂ν.toMeasure) *
          (∫ σ, (σ b).val 0 * (σ d).val 0 ∂ν.toMeasure) +
        (∫ σ, (σ a).val 0 * (σ d).val 0 ∂ν.toMeasure) *
          (∫ σ, (σ b).val 0 * (σ c).val 0 ∂ν.toMeasure))
    (x : Fin 4 → Site) : latticeCumulant ν x ≤ 0 := by
  simp only [latticeCumulant, Fin.prod_univ_four, sub_nonpos, wickSum]
  exact h _ _ _ _

variable {n : ℕ} {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}

/-- Absolute summability holds over all tuples, independently of the
order of the spatial cutoffs. -/
theorem summable_moment_norm (ν : ProbabilityMeasure (SpinConfiguration N)) (b : Spacing)
    (l : Fin n → Fin N) (f : Fin n → RealTest) :
    Summable (fun x : Fin n → Site =>
      ‖(∏ i, sampleCoeff ν b (f i) (x i)) * spinMoment ν l x‖) := by
  let c (i : Fin n) (x : Site) := ‖sampleCoeff ν b (f i) x‖
  refine summable_of_sum_le (c := ∏ i, ∑' x, c i x) (fun _ => norm_nonneg _) ?_
  intro U
  obtain ⟨r,hr⟩ := ((tupleBox_tendsto n).eventually (eventually_ge_atTop U)).exists
  refine (Finset.sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => norm_nonneg _)).trans ?_
  rw [Finset.sum_map]
  calc
    _ ≤ ∑ z : Fin n → ↥(box r), ∏ i, c i (z i).val := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [norm_mul, norm_prod]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (norm_spinMoment_le _ _ _)
    _ = ∏ i, ∑ x : ↥(box r), c i x.val :=
      (Fintype.prod_sum (fun i (x : ↥(box r)) => c i x.val)).symm
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
      intro i _
      rw [Finset.sum_coe_sort]
      exact (summable_norm_coeff ν b (f i)).sum_le_tsum _ (fun _ _ => norm_nonneg _)

/-- The sum on the full lattice is the moment of the actual vector
field law, with one spacing and normalization for the whole word. -/
theorem hasSum_moment (hF : IsLatticeField (varianceUnit ν hg) F)
    (b : Spacing) (l : Fin n → Fin N) (f : Fin n → RealTest) :
    HasSum (fun x : Fin n → Site =>
      (∏ i, sampleCoeff ν b (f i) (x i)) * spinMoment ν l x)
      (mixedMoment (ν.map (F b)) (fun i => componentTest (l i) (f i))) := by
  rw [hF.mixedMoment_map]
  refine hasSum_of_subseq_of_summable (summable_moment_norm ν b l f) (tupleBox_tendsto n) ?_
  refine ((tendsto_cutoff_product hF b l f).comp box_tendsto).congr fun r => ?_
  simp only [Function.comp_apply, cutoff, integral_product_weightedSpin, Finset.sum_map]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh
end
