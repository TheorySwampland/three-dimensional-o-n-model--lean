module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Kernel

/-! Count the candidate pairings separately on each observed bond record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Classical

variable {A : Finset Site} {s L t : ℕ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {δ : ℝ}

def weight (μ : ProbabilityMeasure (SpinConfiguration 2)) (ω : BondState A) : ℝ :=
  ∫ σ, kernel ω σ ∂μ.toMeasure

theorem weight_nonneg (μ : ProbabilityMeasure (SpinConfiguration 2)) (ω : BondState A) :
    0 ≤ weight μ ω := integral_nonneg (kernel_nonneg ω)

theorem total (μ : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) :
    (∑ ω : BondState A, weight μ ω) = 1 := by
  rw [show (∑ ω : BondState A, weight μ ω) =
      ∫ σ, ∑ ω : BondState A, kernel ω σ ∂μ.toMeasure from
    (integral_finsetSum _ (fun ω _ =>
      (continuous_kernel ω).integrable_of_hasCompactSupport (.of_compactSpace _))).symm]
  simp [sum_kernel]

theorem failure_le_one (t L : ℕ) : failure t L ≤ 1 := by
  let μ := punctured t (4 * L)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (Bad (64 * t) L) _)
    (fun ω _ _ => weight_nonneg μ ω)).trans_eq (total μ _)

def fiber (s L : ℕ) (ρ : BondState A) : Finset (BondState A) :=
  Finset.univ.filter fun ω => record s L ω = ρ

def mass (μ : ProbabilityMeasure (SpinConfiguration 2)) (s L : ℕ) (ρ : BondState A) : ℝ :=
  ∑ ω ∈ fiber s L ρ, weight μ ω

theorem mass_nonneg (μ : ProbabilityMeasure (SpinConfiguration 2))
    (s L : ℕ) (ρ : BondState A) : 0 ≤ mass μ s L ρ :=
  Finset.sum_nonneg fun ω _ => weight_nonneg μ ω

/-- The cost of four specified connections after the end data have been
recorded. A zero-mass record requires no special convention. -/
def PairEstimate (μ : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site)
    (s L : ℕ) (δ : ℝ) : Prop :=
  ∀ ρ : BondState A, ∀ w ∈ choices s L ρ,
    (∑ ω ∈ fiber s L ρ with Matched w ω, weight μ ω) ≤
      2 ^ count s L ρ * δ ^ 4 * mass μ s L ρ

private theorem cover (hs : 1 ≤ s) (hL : 64 * s ≤ L) (ρ : BondState A) :
    (∑ ω ∈ fiber s L ρ with Bad s L ω, weight μ ω) ≤
      ∑ w ∈ choices s L ρ, ∑ ω ∈ fiber s L ρ with Matched w ω, weight μ ω := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω hω => ?_
  have hn (w : Pick) (_ : w ∈ choices s L ρ) :
      0 ≤ if Matched w ω then weight μ ω else 0 :=
    ite_nonneg (weight_nonneg _ _) le_rfl
  by_cases hb : Bad s L ω
  · obtain ⟨w, hw, he⟩ := choose_pairs hs hL hb
    rw [(Finset.mem_filter.mp hω).2] at hw
    rw [ite_eq_left hb]
    exact (ite_eq_left he).symm.le.trans (Finset.single_le_sum hn hw)
  · rw [ite_eq_right hb]
    exact Finset.sum_nonneg hn

def toll (k : ℕ) : ℝ := (k : ℝ) ^ 8 * 2 ^ k

theorem PairEstimate.record_bound (h : PairEstimate μ A s L δ)
    (hs : 1 ≤ s) (hL : 64 * s ≤ L) (ρ : BondState A) :
    (∑ ω ∈ fiber s L ρ with Bad s L ω, weight μ ω) ≤
      toll (count s L ρ) * mass μ s L ρ * δ ^ 4 := by
  refine (cover hs hL ρ).trans ((Finset.sum_le_sum (h ρ)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((choices s L ρ).card : ℝ) ≤ (count s L ρ : ℝ) ^ 8 :=
    by exact_mod_cast card_choices s L ρ
  refine (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (by positivity) (mass_nonneg μ s L ρ))).trans_eq ?_
  unfold toll
  ring

theorem PairEstimate.bound (h : PairEstimate μ A s L δ) (hs : 1 ≤ s) (hL : 64 * s ≤ L) :
    (∑ ω : BondState A with Bad s L ω, weight μ ω) ≤
      (∑ ρ : BondState A, toll (count s L ρ) * mass μ s L ρ) * δ ^ 4 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := record s L)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ _ => ?_
  rw [Finset.filter_filter]
  simpa only [fiber, Finset.filter_filter, and_comm] using h.record_bound hs hL ρ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
