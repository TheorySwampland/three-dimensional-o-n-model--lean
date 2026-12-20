module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockSample
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CellCutoff
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CellCollar
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveReading

/-! The collar error for the indicator tests of longitudinal-zero/proof.md, line 33.
One smooth cutoff works on every dyadic lattice finer than the collar resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)

def cutoffWeight (n j : ℕ) (b : Cell j) (f : RealTest) (i : Cell (n - j)) : ℝ :=
  1 - f (samplePoint (dyadicScale n) (blockSite n j b i))

theorem exists_block_cutoff_spec (j l : ℕ) (b : Cell j) :
    ∃ f : RealTest, HasCompactSupport (⇑f) ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x : Point 2, (∀ d, (2 : ℝ)^j * x d - (site j b d : ℝ) ∈
        Set.Icc (1/(2 : ℝ)^l) (1-1/(2 : ℝ)^l)) → f x = 1) ∧
      (∀ x : Point 2, f x ≠ 0 → ∀ d, (2 : ℝ)^j * x d - (site j b d : ℝ) ∈ Set.Ioo 0 1) ∧
      ∀ n : ℕ, j + l ≤ n →
      (∀ i, |cutoffWeight n j b f i| ≤ 1) ∧
      (∀ i, i ∉ cellCollar (n - j) l → cutoffWeight n j b f i = 0) ∧
      ∀ {N : ℕ+} (ν : ProbabilityMeasure (SpinConfiguration N)) (F : Spin N → ℝ)
        (σ : SpinConfiguration N),
        blockSample ν F n j b σ - scalarSample ν F (dyadicScale n) f σ =
          weightedSample ν F (blockSite n j b) (cutoffWeight n j b f) ((2 : ℝ) ^ n) σ := by
  obtain ⟨f, hf, hb, hi, ho⟩ := exists_cell_cutoff j l b
  refine ⟨f, hf, hb, hi, ho, fun n hn => ?_⟩
  have hj : j ≤ n := by omega
  have hl : l ≤ n - j := by omega
  refine ⟨fun i => ?_, fun i h => ?_, ?_⟩
  · obtain ⟨hu, hv⟩ := hb (samplePoint (dyadicScale n) (blockSite n j b i))
    rw [cutoffWeight, abs_of_nonneg (sub_nonneg.mpr hv)]
    exact sub_le_self _ hu
  · rw [cutoffWeight, hi, sub_self]
    intro d
    rw [samplePoint_blockSite hj]
    exact cell_interior_bounds hl h d
  · intro N ν F σ
    let S := Finset.univ.image (blockSite n j b)
    have hz (x : Site) (hx : x ∉ S) : f (samplePoint (dyadicScale n) x) = 0 := by
      by_contra h
      obtain ⟨i, hi'⟩ := exists_blockSite hj b (ho _ h)
      exact hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi'⟩)
    rw [scalarSample, tsum_eq_sum (s := S) (fun x hx => by rw [hz x hx, zero_mul, mul_zero])]
    unfold S
    rw [Finset.sum_image (blockSite_injective n j b).injOn, ← Finset.mul_sum]
    simp only [blockSample, weightedSample, cutoffWeight, dyadicScale, sub_mul,
      Finset.sum_sub_distrib]
    rw [← mul_sub]

theorem exists_block_cutoff (j l : ℕ) (b : Cell j) :
    ∃ f : RealTest, HasCompactSupport (⇑f) ∧ ∀ n : ℕ, j + l ≤ n →
      (∀ i, |cutoffWeight n j b f i| ≤ 1) ∧
      (∀ i, i ∉ cellCollar (n - j) l → cutoffWeight n j b f i = 0) ∧
      ∀ {N : ℕ+} (ν : ProbabilityMeasure (SpinConfiguration N)) (F : Spin N → ℝ)
        (σ : SpinConfiguration N),
        blockSample ν F n j b σ - scalarSample ν F (dyadicScale n) f σ =
          weightedSample ν F (blockSite n j b) (cutoffWeight n j b f) ((2 : ℝ) ^ n) σ := by
  obtain ⟨f, hf, _, _, _, hcut⟩ := exists_block_cutoff_spec j l b
  exact ⟨f, hf, hcut⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
