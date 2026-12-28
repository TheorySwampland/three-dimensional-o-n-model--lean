module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Marginal
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Sparse

/-! A small projected amplitude costs a uniform independent factor per distinct period site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement (continuous_height)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {I T : Type} [Fintype I] [AddCommGroup T] [Fintype T]
  {β h : ℝ} {p : Site →+ T}

open Stiffness.Frozen (cutoff cutoff_mem cutoff_one continuous_cutoff)
open PhaseDiagram.Sign (height)
variable {δ ε : ℝ}

def amplitude (v : Spin N) (σ : T → Spin N) (x : T) := |height v (σ x)|

omit [AddCommGroup T] [Fintype T] in
theorem continuous_amplitude (v : Spin N) (i : T) :
    Continuous fun σ => amplitude v σ i :=
  ((continuous_height v).comp (continuous_apply i)).abs

theorem sparse_at (j : I ↪ T) (v : Spin N) (hδ : 0 < δ)
    (hcut : (∫ s, cutoff δ (height v s) ∂sphereLaw N) ≤ ε) (β h : ℝ) (p : Site →+ T) :
    (Ghost.law N β p h).real {σ | ∀ i, amplitude v σ (j i) < δ} ≤
      (expense β h * ε)^Fintype.card I := by
  let G (η : I → Spin N) := ∏ i, cutoff δ (height v (η i))
  have hc : Continuous G := continuous_finsetProd _ fun i _ => (continuous_cutoff δ).comp
    ((continuous_height v).comp (continuous_apply i))
  have hg (η) : 0 ≤ G η := Finset.prod_nonneg fun _ _ => (cutoff_mem _ _).1
  have hb (η) : ‖G η‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hg η)]
    exact (Finset.prod_le_prod₀ (fun _ _ => (cutoff_mem _ _).1)
      (fun _ _ => (cutoff_mem _ _).2)).trans_eq (Finset.prod_const_one)
  have hm : MeasurableSet {σ | ∀ i, amplitude v σ (j i) < δ} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt (continuous_amplitude v (j i)).measurable measurable_const
  have he : (∫ η, G η ∂spinProduct N I) = (∫ s, cutoff δ (height v s) ∂sphereLaw N)^Fintype.card I := by
    have h' := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : I => sphereLaw N)
      fun _ s => cutoff δ (height v s)
    rw [Finset.prod_const, Finset.card_univ] at h'
    exact h'
  rw [← integral_indicator_one hm]
  refine le_trans ?_ ((pattern_le β h p j hc.measurable hg hb).trans ?_)
  · refine integral_mono ((integrable_const (1:ℝ)).indicator hm)
      ((hc.comp (continuous_sample N j)).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    intro σ
    by_cases hz : σ ∈ {σ | ∀ i, amplitude v σ (j i) < δ}
    · rw [Set.indicator_of_mem hz]
      exact le_of_eq (Finset.prod_eq_one fun i _ => cutoff_one hδ (hz i)).symm
    rw [Set.indicator_of_notMem hz]
    exact hg _
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg fun _ => (cutoff_mem _ _).1) hcut _)
    (pow_nonneg (expense_pos _ _).le _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
