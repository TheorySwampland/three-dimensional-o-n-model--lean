module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Law
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.UniformSpace.Ascoli

/-! Laws of random paths with uniformly integrable bounds and Lipschitz constants
on compact intervals are tight for locally uniform convergence,
continuity/orbit-score.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory Set
open scoped Topology ENNReal


/-- Paths with prescribed bounds and Lipschitz constants on the intervals `[-j, j]`. -/
def tame (M : ℕ → ℝ) : Set Path :=
  {q | ∀ j : ℕ, (∀ t : ℝ, |t| ≤ j → |q t| ≤ M j) ∧
    ∀ s t : ℝ, |s| ≤ j → |t| ≤ j → |q s - q t| ≤ M j * |s - t|}

theorem isCompact_tame (M : ℕ → ℝ) : IsCompact (tame M) := by
  let S : Set (ℝ → ℝ) := {q | ∀ j : ℕ, (∀ t : ℝ, |t| ≤ j → |q t| ≤ M j) ∧
    ∀ s t : ℝ, |s| ≤ j → |t| ≤ j → |q s - q t| ≤ M j * |s - t|}
  have near (t₀ : ℝ) : ∀ᶠ t : ℝ in 𝓝 t₀, |t| ≤ (⌈|t₀| + 1⌉₊ : ℕ) := by
    have h : ∀ᶠ t in 𝓝 t₀, |t| < |t₀| + 1 :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    exact h.mono fun t ht => ht.le.trans (Nat.le_ceil _)
  have mod (t₀ : ℝ) (C : ℝ) : Tendsto (fun t => C * |t₀ - t|) (𝓝 t₀) (𝓝 0) := by
    have h : Continuous fun t => C * |t₀ - t| := by fun_prop
    simpa using h.tendsto t₀
  have hcont {q : ℝ → ℝ} (hq : q ∈ S) : Continuous q := by
    refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ?_ (mod t₀ (M ⌈|t₀| + 1⌉₊)))
    filter_upwards [near t₀] with t ht
    rw [dist_comm, Real.dist_eq]
    exact (hq _).2 t₀ t (near t₀).self_of_nhds ht
  have himage : ContinuousMap.toFun '' tame M = S := by
    ext q
    refine ⟨?_, fun hq => ⟨⟨q, hcont hq⟩, hq, rfl⟩⟩
    rintro ⟨p, hp, rfl⟩
    exact hp
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ fun t₀ => ?_
  · rw [himage]
    refine (isCompact_univ_pi fun t : ℝ => isCompact_Icc (a := -M ⌈|t|⌉₊) (b := M ⌈|t|⌉₊)).of_isClosed_subset
      ?_ fun q hq t _ => abs_le.mp ((hq ⌈|t|⌉₊).1 t (Nat.le_ceil _))
    simp only [S, ofPred_forall, ofPred_and]
    refine isClosed_iInter fun j => IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
      exact isClosed_le ((continuous_apply t).abs) continuous_const
    · refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => ?_
      exact isClosed_le (((continuous_apply s).sub (continuous_apply t)).abs) continuous_const
  · refine Metric.equicontinuousAt_of_continuity_modulus _ (mod t₀ (M ⌈|t₀| + 1⌉₊)) _ ?_
    filter_upwards [near t₀] with t ht q
    rw [Real.dist_eq]
    exact (q.2 _).2 t₀ t (near t₀).self_of_nhds ht

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {Q : ι → Ω → Path}

/-- The law of a random path. -/
def pathLaw (ν : Measure Ω) [IsProbabilityMeasure ν] {q : Ω → Path} (hq : Measurable q) :
    ProbabilityMeasure Path := ⟨ν.map q, (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance⟩

theorem isTight_pathLaw (hQ : ∀ i, Measurable (Q i)) {Θ : ι → ℕ → Ω → ℝ} {B : ℕ → ℝ}
    (hi : ∀ i j, Integrable (Θ i j) ν) (h0 : ∀ i j ω, 0 ≤ Θ i j ω)
    (hB : ∀ i j, ∫ ω, Θ i j ω ∂ν ≤ B j)
    (hb : ∀ i (j : ℕ) ω, ∀ t : ℝ, |t| ≤ j → |Q i ω t| ≤ Θ i j ω)
    (hl : ∀ i (j : ℕ) ω, ∀ s t : ℝ, |s| ≤ j → |t| ≤ j → |Q i ω s - Q i ω t| ≤ Θ i j ω * |s - t|) :
    IsTightMeasureSet {((μ : ProbabilityMeasure Path) : Measure Path) |
      μ ∈ range fun i => pathLaw ν (hQ i)} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e, he, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  let M (j : ℕ) : ℝ := (|B j| + 1) / e j
  have hM (j : ℕ) : 0 < M j := div_pos (by positivity) (NNReal.coe_pos.mpr (he j))
  refine ⟨tame M, isCompact_tame M, ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  change (ν.map (Q i)) (tame M)ᶜ ≤ ε
  rw [Measure.map_apply (hQ i) (isCompact_tame M).isClosed.measurableSet.compl]
  have hsub : Q i ⁻¹' (tame M)ᶜ ⊆ ⋃ j, {ω | M j ≤ Θ i j ω} := by
    intro ω hω
    by_contra hn
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hn
    refine hω fun j => ⟨fun t ht => (hb i j ω t ht).trans (hn j).le, fun s t hs ht => ?_⟩
    exact (hl i j ω s t hs ht).trans (mul_le_mul_of_nonneg_right (hn j).le (abs_nonneg _))
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (le_trans ?_ hsum.le))
  refine _root_.tsum_le_tsum fun j => ?_
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν (h0 i j)) (hi i j) (M j)
  have h2 : ν.real {ω | M j ≤ Θ i j ω} ≤ e j := by
    have h3 : M j * ν.real {ω | M j ≤ Θ i j ω} ≤ |B j| + 1 :=
      h1.trans ((hB i j).trans ((le_abs_self _).trans (by linarith)))
    have h4 : |B j| + 1 = M j * e j := by
      have := (NNReal.coe_pos.mpr (he j)).ne'
      simp only [M]
      field_simp
    rw [h4] at h3
    exact le_of_mul_le_mul_left h3 (hM j)
  rw [← ENNReal.ofReal_coe_nnreal, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
