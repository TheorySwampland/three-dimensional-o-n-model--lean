module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockDifference
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WeightedMoment
import Mathlib.Tactic.Positivity

/-! Approximation in second moment for longitudinal-zero/proof.md, lines 33 and 108–112.
Choose the collar resolution before the lattice scale. Its relative volume
controls the error uniformly over all finer lattices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {F : Spin N → ℝ}

private theorem exists_block_sequence (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hF : PolynomialField.IsPolynomial F) (j : ℕ) (b : Cell j) :
    ∃ (f : ℕ → Critical.RealTest) (d : ℕ → ℝ),
      (∀ l, HasCompactSupport (⇑(f l))) ∧ (∀ l x, f l x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ l x, f l x ≠ 0 → ∀ i, (2 : ℝ)^j * x i - (site j b i : ℝ) ∈ Set.Ioo 0 1) ∧
      (∀ x : Point 2, (∀ i, (2 : ℝ)^j * x i - (site j b i : ℝ) ∈ Set.Ioo 0 1) →
        ∀ᶠ l in atTop, f l x = 1) ∧ Tendsto d atTop (𝓝 0) ∧ ∀ l, ∀ᶠ n in atTop,
      (∫ σ, (blockSample ν F n j b σ - scalarSample ν F (dyadicScale n) (f l) σ) ^ 2
        ∂ν.toMeasure) ≤ d l := by
  obtain ⟨C, _, hC⟩ := exists_weighted_moments he hβ hF
  choose f hf hb hi ho hcut using fun l => exists_block_cutoff_spec j l b
  let D (l : ℕ) := 1 - (((2^l - 2 : ℕ) : ℝ) / (2 : ℝ)^l)^3
  have ht : Tendsto D atTop (𝓝 0) := tendsto_cellCollar_ratio
  have ht' : Tendsto (fun l => C * ((D l)^2 + D l)) atTop (𝓝 0) := by
    simpa using ((ht.pow 2).add ht).const_mul C
  refine ⟨f, _, hf, hb, ho, ?_, ht', fun l => ?_⟩
  · intro x hx
    have hδ : Tendsto (fun l : ℕ => 1 / (2 : ℝ)^l) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hinner : ∀ᶠ l : ℕ in atTop, ∀ i, (2 : ℝ)^j * x i - (site j b i : ℝ) ∈
        Set.Icc (1 / (2 : ℝ)^l) (1 - 1 / (2 : ℝ)^l) := by
      refine eventually_all.mpr fun i => ?_
      filter_upwards [hδ.eventually_lt_const (hx i).1,
        hδ.eventually_lt_const (sub_pos.mpr (hx i).2)] with l hl hu
      exact ⟨hl.le, le_sub_comm.mp hu.le⟩
    exact hinner.mono fun l hl => hi l x hl
  filter_upwards [eventually_ge_atTop (j + l)] with n hn
  obtain ⟨hw, hs, hd⟩ := hcut l n hn
  have hr : ((cellCollar (n - j) l).card : ℝ) / ((2 : ℝ)^(n - j))^3 = D l :=
    cellCollar_ratio (by omega)
  have hD : 0 ≤ D l := hr ▸ by positivity
  have hc : ((cellCollar (n - j) l).card : ℝ) ≤ D l * ((2 : ℝ)^n)^3 := by
    rw [(div_eq_iff (by positivity)).mp hr]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.sub_le n j)) 3) hD
  simp only [hd]
  exact (hC (blockSite n j b) (cutoffWeight n j b (f l)) (cellCollar (n - j) l)
    ((2 : ℝ)^n) (D l) (blockSite_injective n j b) hw hs (one_le_pow₀ one_le_two) hD hc).1

theorem exists_unit_approximation (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hF : PolynomialField.IsPolynomial F) :
    ∃ (f : ℕ → Critical.RealTest) (d : ℕ → ℝ),
      (∀ l x, f l x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ l x, f l x ≠ 0 → ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ x : Point 2, (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) → ∀ᶠ l in atTop, f l x = 1) ∧
      Tendsto d atTop (𝓝 0) ∧ ∀ l, ∀ᶠ n in atTop,
      (∫ σ, (fullSample ν F n σ - scalarSample ν F (dyadicScale n) (f l) σ) ^ 2
        ∂ν.toMeasure) ≤ d l := by
  obtain ⟨f, d, _, hb, ho, hi, ht, hd⟩ :=
    exists_block_sequence he hβ hF 0 (fun _ => 0)
  refine ⟨f, d, hb, ?_, ?_, ht, ?_⟩
  · simpa [site] using ho
  · simpa [site] using hi
  · simpa only [blockSample_zero] using hd

theorem exists_block_approximation (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hF : PolynomialField.IsPolynomial F) (j : ℕ) (b : Cell j) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Critical.RealTest, HasCompactSupport (⇑f) ∧ ∀ᶠ n in atTop,
      (∫ σ, (blockSample ν F n j b σ - scalarSample ν F (dyadicScale n) f σ) ^ 2
        ∂ν.toMeasure) ≤ ε := by
  obtain ⟨f, d, hf, _, _, _, ht, hd⟩ := exists_block_sequence he hβ hF j b
  obtain ⟨l, hl⟩ := (ht.eventually_lt_const hε).exists
  exact ⟨f l, hf l, (hd l).mono fun _ h => h.trans hl.le⟩

theorem exists_full_approximation (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hF : PolynomialField.IsPolynomial F) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Critical.RealTest, HasCompactSupport (⇑f) ∧ ∀ᶠ n in atTop,
      (∫ σ, (fullSample ν F n σ - scalarSample ν F (dyadicScale n) f σ) ^ 2
        ∂ν.toMeasure) ≤ ε := by
  simpa only [blockSample_zero] using
    exists_block_approximation he hβ hF 0 (fun _ => 0) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
