module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Panel
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary
import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant
import Mathlib.Tactic.Ring

/-! Cost of changing the discarded sites of the boundary in
os/vector/surface.md, lines 54–64. Only bonds incident to those sites
contribute, and the two densities use the same exterior. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory PhaseDiagram PhaseDiagram.Pressure

variable {N : ℕ+}

private theorem energy_change (S : Finset LatticeBond) (D : Finset Site)
    (σ τ : SpinConfiguration N) (he : ∀ x ∉ D, σ x = τ x) :
    |energy N S σ - energy N S τ| ≤ 12 * (D.card : ℝ) := by
  let J := S ∩ incidentBonds D
  have hJ : (J.card : ℝ) ≤ 6 * (D.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (show J ⊆ incidentBonds D from Finset.inter_subset_right)).trans
      (XY.Current.Label.card_incident_le D)
  have h : energy N J σ - energy N J τ = energy N S σ - energy N S τ := by
    simp only [energy_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_subset (show J ⊆ S from Finset.inter_subset_left) ?_
    intro e hs hn
    have hd : e ∉ incidentBonds D := fun h => hn (Finset.mem_inter.mpr ⟨hs,h⟩)
    rw [mem_incident, not_or] at hd
    rw [bondValue_apply, bondValue_apply, he _ hd.1, he _ hd.2, sub_self]
  rw [← h]
  exact (abs_sub _ _).trans ((add_le_add ((abs_energy_le _ _).trans hJ)
    ((abs_energy_le _ _).trans hJ)).trans_eq (by ring))

theorem window_change (β : ℝ) (B D : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (σ τ : SpinConfiguration N) (he : ∀ x ∈ B, x ∉ D → σ x = τ x) :
    |Real.log (windowDensity N B (β,μ) (fun i => σ i.val)) -
      Real.log (windowDensity N B (β,μ) (fun i => τ i.val))| ≤ 12 * |β| * D.card := by
  have hi (η : Pattern N B) : Integrable (fun ρ => conditionalDensity β B ρ η) μ.toMeasure := by
    have hc : Continuous fun ρ => conditionalDensity β B ρ η :=
      (continuous_conditionalDensity N B).comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h (u v : SpinConfiguration N) (hu : ∀ x ∈ B, x ∉ D → u x = v x) :
      Real.log (windowDensity N B (β,μ) (fun i => u i.val)) -
        Real.log (windowDensity N B (β,μ) (fun i => v i.val)) ≤ 12 * |β| * D.card := by
    rw [sub_le_iff_le_add, ← Real.log_exp (12 * |β| * D.card),
      ← Real.log_mul (Real.exp_pos _).ne' (windowDensity_pos _ _ _).ne']
    apply Real.log_le_log (windowDensity_pos _ _ _)
    rw [windowDensity_apply, windowDensity_apply, ← integral_const_mul]
    refine integral_mono (hi _) ((hi _).const_mul _) ?_
    intro ρ
    simp only [conditionalDensity, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (partition_pos _ _ _).le
    rw [weight_energy, weight_energy, ← Real.exp_add, Real.exp_le_exp,
      ← sub_le_iff_le_add, ← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (energy_change _ D _ _ ?_) (abs_nonneg β)).trans_eq (by ring)
    intro x hx
    by_cases hB : x ∈ B
    · simp only [fillRegion, dite_eq_left hB, hu x hB hx]
    · simp only [fillRegion, dite_eq_right hB]
  exact abs_sub_le_iff.mpr ⟨h σ τ he, h τ σ fun x hx hd => (he x hx hd).symm⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
