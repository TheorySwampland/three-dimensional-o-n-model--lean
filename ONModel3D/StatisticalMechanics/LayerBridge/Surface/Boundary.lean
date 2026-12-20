module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Panel
import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! For fixed boundary spins, the interior contributes the same factor
to both window densities. See os/vector/surface.md, lines 54–64. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (mem_internal)

variable {N : ℕ+}

def likelihood (β : ℝ) (B : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (σ : SpinConfiguration N) : ℝ :=
  Real.log (windowDensity N B (β,μ) (fun i => σ i.val)) -
    Real.log (windowDensity N B (β,ν) (fun i => σ i.val))

theorem continuous_likelihood (β : ℝ) (B : Finset Site)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) : Continuous (likelihood β B μ ν) := by
  have hc (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      Continuous (fun σ : SpinConfiguration N =>
        Real.log (windowDensity N B (β,ρ) (fun i => σ i.val))) :=
    ((windowDensity N B (β,ρ)).continuous.log (fun η => (windowDensity_pos β ρ η).ne')).comp
      (continuous_pi fun i => continuous_apply i.val)
  exact (hc μ).sub (hc ν)

private theorem energy_difference (L : ℕ) (hL : 0 < L) {σ τ : SpinConfiguration N}
    (h : ∀ x ∈ boundary L, σ x = τ x) (ω : SpinConfiguration N) :
    energy N (incidentBonds (box L)) (fillRegion (box L) ω (fun i => σ i.val)) -
      energy N (incidentBonds (box L)) (fillRegion (box L) ω (fun i => τ i.val)) =
    energy N (incidentBonds (box (L-1))) σ - energy N (incidentBonds (box (L-1))) τ := by
  have hi : box (L-1) ⊆ box L := by
    simpa only [Nat.sub_add_cancel hL] using box_succ (L-1)
  have he (x : Site) (hx : x ∉ box (L-1)) :
      fillRegion (box L) ω (fun i => σ i.val) x = fillRegion (box L) ω (fun i => τ i.val) x := by
    by_cases hm : x ∈ box L
    · simp only [fillRegion, dite_eq_left hm]
      exact h x (Finset.mem_sdiff.mpr ⟨hm, hx⟩)
    · simp only [fillRegion, dite_eq_right hm]
  simp only [energy_apply, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (incident_mono hi)]
  · refine Finset.sum_congr rfl fun e hx => ?_
    have hb := XY.Current.Packing.incident_box (L-1) hx
    rw [Nat.sub_add_cancel hL] at hb
    obtain ⟨hs, ht⟩ := mem_internal.mp hb
    simp only [bondValue_apply, fillRegion, dite_eq_left hs, dite_eq_left ht]
  · intro e _ hx
    obtain ⟨hs, ht⟩ := not_or.mp (mt mem_incident.mpr hx)
    simp only [bondValue_apply, he _ hs, he _ ht, sub_self]

theorem likelihood_boundary (β : ℝ) (L : ℕ) (hL : 0 < L)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    DependsOn (likelihood β (box L) μ ν) (boundary L : Set Site) := by
  intro σ τ h
  let c := β * (energy N (incidentBonds (box (L-1))) σ - energy N (incidentBonds (box (L-1))) τ)
  have hw (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      windowDensity N (box L) (β,ρ) (fun i => σ i.val) =
        Real.exp c * windowDensity N (box L) (β,ρ) (fun i => τ i.val) := by
    rw [windowDensity_apply, windowDensity_apply, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [conditionalDensity, conditionalDensity, weight_energy, weight_energy,
      ← mul_div_assoc, ← Real.exp_add]
    unfold c
    rw [← energy_difference L hL h ω, ← mul_add, sub_add_cancel]
  rw [likelihood, likelihood, hw μ, hw ν,
    Real.log_mul (Real.exp_pos _).ne' (windowDensity_pos β μ _).ne',
    Real.log_mul (Real.exp_pos _).ne' (windowDensity_pos β ν _).ne', add_sub_add_left_eq_sub]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
