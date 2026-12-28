module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Transfer

/-! The finite set of mirror radii shares a common cutoff.
Passing to the limit preserves the transfer exponent and constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p C : ℝ}

/-- Extend the power transfer without any new constants. -/
theorem Transfers.l2 (h : Transfers ν p C) (hν : IsFreeBoundaryState betaChi ν) :
    TransfersL2 ν p C := by
  filter_upwards [h, eventually_gt_atTop 0] with r htr hr L hL X hX hx hs A hA hB
  have hi := hx.integrable (by norm_num)
  have h₁ := tendsto_prediction_cut hν hX hi hs hr le_rfl
  have h₂ := tendsto_prediction_cut hν hX hi hs (by omega : 0 < L) (by omega)
  have ht : Tendsto id (𝓝[>] A) (𝓝 A) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ((ht.const_add ((r : ℝ) ^ p * prediction X r)).const_mul C)
  filter_upwards [self_mem_nhdsWithin] with B hAB
  have he : ∀ᶠ j in atTop, ∀ s ∈ Set.Icc (2 * r) L,
      (s : ℝ) ^ p * mirror ν (orbitCut X j) s ≤ B := by
    refine (eventually_all_finite (Set.finite_Icc _ _)).mpr fun s h' => ?_
    exact ((tendsto_mirror_cut hν hX hx s).const_mul ((s : ℝ) ^ p)).eventually_le_const
      ((hB s h'.1 h'.2).trans_lt hAB)
  refine le_of_tendsto_of_tendsto (h₂.const_mul ((L : ℝ) ^ p))
    (((h₁.const_mul ((r : ℝ) ^ p)).add_const B).const_mul C) ?_
  filter_upwards [he] with j hj
  exact htr L hL _ (orbitCut_bounded hX j) (orbitCut_dependsOn hs j)
    B (hA.trans (le_of_lt hAB)) fun s hu hv => hj s ⟨hu, hv⟩

theorem Detects.transfersL2 (h : Detects ν) (hν : IsFreeBoundaryState betaChi ν)
    (hc : PredictionComparison IsBoundedObservable) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ TransfersL2 ν p C := by
  obtain ⟨C, hC, htr⟩ := h.transfers hc hp
  exact ⟨C, hC, htr.l2 hν⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
