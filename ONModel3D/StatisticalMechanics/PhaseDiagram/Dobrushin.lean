module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Oscillation
public import ONModel3D.StatisticalMechanics.Specification

/-! High-temperature Gibbs uniqueness by the single-site oscillation
estimate. Each finite sweep contracts the total bound, including the
contributions at newly reached sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {S : Finset Site} {w : Site → ℝ} {F : C(SpinConfiguration N,ℝ)}

def discrepancy (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (F : C(SpinConfiguration N,ℝ)) : ℝ :=
  ‖(∫ σ, F σ ∂μ.toMeasure) - (∫ σ, F σ ∂ν.toMeasure)‖

theorem integral_updateTest (hμ : IsGibbsState β μ) (y : Site) (F : C(SpinConfiguration N,ℝ)) :
    (∫ σ, updateTest β y F σ ∂μ.toMeasure) = ∫ σ, F σ ∂μ.toMeasure := by
  rw [integral_update_of_gibbs hμ {y}
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_updateLaw]
  rfl

theorem discrepancy_update (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν) (y : Site)
    (F : C(SpinConfiguration N,ℝ)) :
    discrepancy μ ν (updateTest β y F) = discrepancy μ ν F := by
  rw [discrepancy,integral_updateTest hμ,integral_updateTest hν]
  rfl

theorem OscillationBound.discrepancy_le (h : OscillationBound F S w)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    discrepancy μ ν F ≤ ∑ i ∈ S, w i := by
  have h1 (σ : SpinConfiguration N) : ‖F σ - ∫ τ, F τ ∂ν.toMeasure‖ ≤ ∑ i ∈ S, w i := by
    have ht := norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
      (f := fun τ => F σ - F τ) (Eventually.of_forall (h.global_bound σ))
    rw [integral_sub (integrable_const _)
      (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))] at ht
    simpa using ht
  have ht := norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
    (f := fun σ => F σ - ∫ τ, F τ ∂ν.toMeasure) (Eventually.of_forall h1)
  rw [integral_sub (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _)] at ht
  simpa only [discrepancy,integral_const,probReal_univ,one_smul,mul_one] using ht

/-- Update each member of `T` once. Its previous influence can only have
increased while updating other sites, so its original bound is sufficient
for the deduction in the right-hand side. -/
theorem discrepancy_sweep (hβ : |β| ≤ 1/1000) (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ (A : Finset Site) (u : Site → ℝ) (G : C(SpinConfiguration N,ℝ)),
      OscillationBound G A u → discrepancy μ ν G ≤ C * ∑ i ∈ A, u i)
    (h : OscillationBound F S w) (T : Finset Site) (ht : T ⊆ S) :
    discrepancy μ ν F ≤ C * ((∑ i ∈ S, w i) - (∑ i ∈ T, w i) / 2) := by
  induction T using Finset.induction_on generalizing S w F with
  | empty => simpa using hb _ _ _ h
  | @insert y T hy ih =>
    have hs : y ∈ S := ht (Finset.mem_insert_self _ _)
    have ht' : T ⊆ S ∪ neighborhood {y} := fun _ hi =>
      Finset.mem_union_left _ (ht (Finset.mem_insert_of_mem hi))
    have hm : ∑ i ∈ T, w i ≤ ∑ i ∈ T, redistribute y w i :=
      Finset.sum_le_sum fun i hi => redistribute_other h.nonneg (fun he => hy (he ▸ hi))
    rw [← discrepancy_update hμ hν y F]
    refine (ih (h.update hβ y) ht').trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [Finset.sum_insert hy]
    linarith only [hm,h.redistribute_total hs]

theorem discrepancy_pow (hβ : |β| ≤ 1/1000) (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (n : ℕ) (h : OscillationBound F S w) :
    discrepancy μ ν F ≤ (1/2 : ℝ)^n * ∑ i ∈ S, w i := by
  induction n generalizing S w F with
  | zero => simpa using h.discrepancy_le μ ν
  | succ n ih =>
    refine (discrepancy_sweep hβ hμ hν (C := (1/2)^n) (by positivity)
      (fun _ _ _ h' => ih h') h S (Finset.Subset.refl _)).trans_eq ?_
    rw [pow_succ]
    ring

/-- In this explicit interval Gibbs uniqueness holds without any symmetry
assumption, uniformly in the positive integer spin dimension. -/
theorem unique_gibbs_high_temperature (N : ℕ+) (hβ : |β| ≤ 1/1000) :
    {μ : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β μ}.Subsingleton := by
  intro μ hμ ν hν
  apply ext_of_observe
  intro S F
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const
    (∑ i ∈ S, if i ∈ S then 2 * ‖F‖ else 0)
  rw [zero_mul] at ht
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n =>
    discrepancy_pow hβ hμ hν n (oscillationBound_observe F)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
