module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.OneComponent
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ZeroRadius
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! Plus-boundary comparison at every nonnegative coupling. The pinned
`IsingI.Gibbs.expectation_le_plus` specializes the argument to the critical
coupling. Here the same finite comparison is needed away from criticality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxConfig boxExteriorSpin boxExteriorWeight boxExteriorExpectation boxExteriorWeight_eq_bonds
    boxBondTarget plusBoxBonds plusMagnetizationLimit boxExpectation localSpin)

variable {β : ℝ} {r : ℕ} {S : Finset Site} {ν μ : ProbabilityMeasure (SpinConfiguration 1)}

private theorem pair_rearrange (a b c d : ℝ) :
    a * b + c * d ≤ min a c * min b d + max a c * max b d := by
  rcases le_total a c with h | h <;> rcases le_total b d with k | k
  · simp [min_eq_left h, min_eq_left k, max_eq_right h, max_eq_right k]
  · rw [min_eq_left h, max_eq_right h, min_eq_right k, max_eq_left k]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [min_eq_right h, max_eq_left h, min_eq_left k, max_eq_right k]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [min_eq_right h, max_eq_left h, min_eq_right k, max_eq_left k, add_comm]

/-- Two ordered boundaries give a four-functions comparison on the same cube. -/
theorem weight_comparison (hβ : 0 ≤ β) {b c : Site → ℝ} (hbc : b ≤ c)
    (σ τ : BoxConfig r) :
    boxExteriorWeight r β b σ * boxExteriorWeight r β c τ ≤
      boxExteriorWeight r β b (σ ⊓ τ) * boxExteriorWeight r β c (σ ⊔ τ) := by
  have hs (x : Site) :
      boxExteriorSpin r b (σ ⊓ τ) x = min (boxExteriorSpin r b σ x) (boxExteriorSpin r c τ x) ∧
      boxExteriorSpin r c (σ ⊔ τ) x = max (boxExteriorSpin r b σ x) (boxExteriorSpin r c τ x) := by
    by_cases hx : x ∈ ConstructiveQFT.Model.Ising3D.ScalingLimit.box r
    · cases ha : σ ⟨x,hx⟩ <;> cases hc : τ ⟨x,hx⟩ <;>
        norm_num [boxExteriorSpin, hx, ha, hc, Pi.inf_apply, Pi.sup_apply, min_def, max_def]
    · simp [boxExteriorSpin, hx, min_eq_left (hbc x), max_eq_right (hbc x)]
  simp only [boxExteriorWeight_eq_bonds, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hβ
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [(hs _).1, (hs _).1, (hs _).2, (hs _).2]
  exact pair_rearrange _ _ _ _

theorem expectation_boundary_mono (hβ : 0 ≤ β) {b c : Site → ℝ} (hbc : b ≤ c)
    {F : BoxConfig r → ℝ} (hF : Monotone F) :
    boxExteriorExpectation r β b F ≤ boxExteriorExpectation r β c F := by
  let W := boxExteriorWeight r β b
  let P := boxExteriorWeight r β c
  let G (σ : BoxConfig r) := F σ - F ⊥
  have hw (σ) : 0 < W σ := Real.exp_pos _
  have hp (σ) : 0 < P σ := Real.exp_pos _
  have hg (σ) : 0 ≤ G σ := sub_nonneg.mpr (hF bot_le)
  have hz : 0 < ∑ σ, W σ := Finset.sum_pos (fun σ _ => hw _) Finset.univ_nonempty
  have hy : 0 < ∑ σ, P σ := Finset.sum_pos (fun σ _ => hp _) Finset.univ_nonempty
  have h := four_functions_theorem_univ (fun σ => G σ * W σ) P W (fun σ => G σ * P σ)
    (fun σ => mul_nonneg (hg σ) (hw σ).le) (fun σ => (hp σ).le) (fun σ => (hw σ).le)
    (fun σ => mul_nonneg (hg σ) (hp σ).le) (by
      intro σ τ
      rw [mul_assoc, mul_left_comm (W (σ ⊓ τ))]
      exact mul_le_mul (show G σ ≤ G (σ ⊔ τ) from sub_le_sub (hF le_sup_left) le_rfl)
        (weight_comparison hβ hbc σ τ) (mul_pos (hw σ) (hp τ)).le (hg _))
  apply (div_le_div_iff₀ hz hy).mpr
  simp only [G, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  change (∑ σ, F σ * W σ) * (∑ σ, P σ) ≤ (∑ σ, F σ * P σ) * (∑ σ, W σ)
  linear_combination h

private def boxTest (hS : S ⊆ box r) (F : C(Pattern 1 S, ℝ)) (η : BoxConfig r) : ℝ :=
  F (fun i => spinEquiv (η ⟨i.val,hS i.property⟩))

private theorem resample_boxTest (β : ℝ) (hS : S ⊆ box r) (F : C(Pattern 1 S, ℝ))
    (σ : SpinConfiguration 1) :
    resample β (box r) (observe F) σ =
      boxExteriorExpectation r β (fun x => (σ x).val 0) (boxTest hS F) := by
  rw [resample, finiteExpectation_box]
  apply congrArg (boxExteriorExpectation r β (fun y => (σ y).val 0))
  funext η
  apply congrArg F
  funext i
  rw [fillRegion, dite_eq_left (hS i.property)]
  rfl

theorem integral_observe_le_plus (hβ : 0 ≤ β) (hg : IsGibbsState β ν) (hS : S ⊆ box r)
    (F : C(Pattern 1 S, ℝ)) (hm : Monotone fun η => F (patternEquiv S η)) :
    (∫ σ, observe F σ ∂ν.toMeasure) ≤ ∫ σ, observe F σ ∂(plusLaw β r).toMeasure := by
  have hmono : Monotone (boxTest hS F) := by
    intro η ξ hη
    exact hm (a := fun i => η ⟨i.val,hS i.property⟩)
      (b := fun i => ξ ⟨i.val,hS i.property⟩) (fun i => hη ⟨i.val,hS i.property⟩)
  rw [(isGibbsState_iff _ _).mp hg (box r) S F, plusLaw, integral_volumeLaw]
  let τ : SpinConfiguration 1 := fun _ => spinEquiv true
  change _ ≤ resample β (box r) (observe F) τ
  have hb (σ : SpinConfiguration 1) : (fun x => (σ x).val 0) ≤ (fun x => (τ x).val 0) := by
    intro x
    simpa [τ,spinEquiv_apply] using (le_abs_self ((σ x).val 0)).trans_eq (abs_coordinate _)
  have hi := (continuous_resample β (box r) (observe F)).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  refine (integral_mono hi (integrable_const (resample β (box r) (observe F) τ)) ?_).trans ?_
  · intro σ
    rw [resample_boxTest β hS, resample_boxTest β hS]
    exact expectation_boundary_mono hβ (hb σ) hmono
  · simp

/-- One plus-boundary cluster dominates every Gibbs state simultaneously on
all increasing cylinder observations. -/
theorem exists_dominating_gibbs (hβ : 0 ≤ β) :
    ∃ μ : ProbabilityMeasure (SpinConfiguration 1), IsGibbsState β μ ∧
      ∀ ν : ProbabilityMeasure (SpinConfiguration 1), IsGibbsState β ν →
        ∀ (S : Finset Site) (F : C(Pattern 1 S, ℝ)), (Monotone fun η => F (patternEquiv S η)) →
          readings ν (observe F) ≤ readings μ (observe F) := by
  obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq (plusLaw β)
  have hg : IsGibbsState β μ := gibbs_of_volume_cluster
    (β := β) (b := fun _ _ => (spinEquiv true).val) (σ := fun _ _ => spinEquiv true)
    tendsto_const_nhds eventually_subset_box (hμ.mapClusterPt.of_comp hφ.tendsto_atTop)
  refine ⟨μ,hg,fun ν hν S F hm => ?_⟩
  apply ge_of_tendsto (tendsto_iff_observe.mp hμ S F)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_subset_box S)] with j hj
  exact integral_observe_le_plus hβ hν hj F hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
