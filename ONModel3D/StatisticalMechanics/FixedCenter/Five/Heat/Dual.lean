module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Scale
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Value
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Mean
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Contact
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.Ring

/-! Differentiate a supporting dual along the Gaussian marginals. At contact, its
two derivatives give precisely the velocity and negative velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport
open Potential

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π ρ : Measure ((ι → ℝ) × (ι → ℝ))}
    {φ ψ : (ι → ℝ) → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

/-- Pair the two dual gradients against the first variations of their respective readings. -/
def variation (μ ν : Measure E) (φ ψ : E → ℝ) (σ : ℝ) (u : P) : ℝ :=
  fderiv ℝ φ u.1 ((-σ) • score μ σ u.1) + fderiv ℝ ψ u.2 ((-σ) • score ν σ u.2)

theorem dual_deriv (h : Dual univ (cost c) ρ φ ψ) (hi : Integrable id μ)
    (hj : Integrable id ν) (hσ : 0 < σ)
    (hρ : IsPlan (observed μ id σ) (observed ν id σ) ρ) :
    Integrable (variation μ ν φ ψ σ) ρ ∧
      HasDerivAt (dualValue μ ν φ ψ) (∫ u, variation μ ν φ ψ σ u ∂ρ) σ := by
  obtain ⟨h1, hd1⟩ := hasDerivAt_heat h.left.choose_spec hi hσ
  obtain ⟨h2, hd2⟩ := hasDerivAt_heat h.right.choose_spec hj hσ
  obtain ⟨hI, he⟩ := integral_pair_sum hρ h1 h2
  exact ⟨hI, (hd1.add hd2).congr_deriv he.symm⟩

theorem variation_eq (hc : Smooth c) (h : Dual univ (cost c) ρ φ ψ) (hσ : 0 < σ)
    (hρ : IsPlan (observed μ id σ) (observed ν id σ) ρ) :
    ∀ᵐ u ∂ρ, variation μ ν φ ψ σ u =
      (-σ) * ∑ i, speed c u i * (score μ σ u.1 i - score ν σ u.2 i) := by
  have h1 := (observed_ac μ measurable_id hσ).ae_le h.left.choose_spec.ae_differentiableAt
  have h2 := (observed_ac ν measurable_id hσ).ae_le h.right.choose_spec.ae_differentiableAt
  filter_upwards [hρ.ae_fst h1, hρ.ae_snd h2, h.eq] with u hφ hψ he
  have hx : u.1 ∈ interior (univ : Set E) := by simp
  have hy : u.2 ∈ interior (univ : Set E) := by simp
  rw [variation, h.fderiv_left hc hx (mem_univ _) he hφ,
    h.fderiv_right hc (mem_univ _) hy he hψ]
  simp only [neg_apply, map_smul, smul_eq_mul, dotProductCLM_apply,
    dotProduct, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Each pair of ordered readings admits a coupling of its posteriors carried by
the order relation. The coupling can be chosen anew for each pair. -/
def OrderedPost (μ ν : Measure E) (σ : ℝ) : Prop :=
  ∀ z w, w ≤ z → ∃ η, IsPlan (post μ id σ z) (post ν id σ w) η ∧ ∀ᵐ u ∂η, u.2 ≤ u.1

variable [DecidableEq ι] {d : ι → ℝ} {k : ℝ}
    {p q a b : (ι → ℝ) → ℝ} {Sp Sq : (ι → ℝ) → ι → ℝ}

theorem variation_bound (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b) (hσ : 0 < σ)
    (hpost : OrderedPost μ ν σ) (hρ : IsPlan (observed μ id σ) (observed ν id σ) ρ)
    (ho : ∀ᵐ u ∂ρ, u.2 ≤ u.1) (h : Dual univ (cost c) ρ φ ψ) :
    (-σ) * (2 * k * (∫ u, cost c u ∂ρ) + ((∫ x, a x ∂μ) + ∫ y, b y ∂ν)) ≤
      ∫ u, variation μ ν φ ψ σ u ∂ρ := by
  have := probability_observed μ measurable_id σ
  have hi := first_moment_compact isCompact_Icc (hp.ae_mem measurableSet_Icc)
  have hj := first_moment_compact isCompact_Icc (hq.ae_mem measurableSet_Icc)
  have hI := (dual_deriv h hi hj hσ hρ).1
  have hC := hρ.integrable_lipschitz (integrable_observed measurable_id hi σ)
    (integrable_observed measurable_id hj σ) hc.lipschitz_cost
  obtain ⟨hA, hA'⟩ := mean_post (integrable_on_box hp hB.left) hσ
  obtain ⟨hD, hD'⟩ := mean_post (integrable_on_box hq hB.right) hσ
  obtain ⟨hAD, he⟩ := integral_pair_sum hρ hA hD
  rw [← hA', ← hD', ← he, ← integral_const_mul (2 * k), ← integral_add (hC.const_mul _) hAD,
    ← integral_const_mul]
  refine integral_mono_ae (((hC.const_mul _).add hAD).const_mul _) hI ?_
  filter_upwards [ho, variation_eq hc.toSmooth h hσ hρ] with u hu heq
  obtain ⟨η, hη, horder⟩ := hpost u.1 u.2 hu
  exact (mul_le_mul_of_nonpos_left
    (score_pairing hd hp hq hSp hSq hc hB hσ u hu hη horder) (neg_nonpos.mpr hσ.le)).trans_eq
      heq.symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
