module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source.Estimate

/-! Quadrature of the reflected square in both variables. The uniform
modulus on the fixed box works simultaneously for the potential at every point
and for the double integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open scoped Classical ENNReal Topology


variable {g g₀ D b : ℕ} {U : Finset Cell} {δ : ℝ}

/-- For pairs of points within the diameters of the fine cells. -/
def Oscillation (D b g : ℕ) (δ : ℝ) : Prop :=
  ∀ p q y z, Node D b p → Node D b q → Node D b y → Node D b z →
    dist p q ≤ 3 * side g → dist y z ≤ 3 * side g →
      |potential b p y ^ 2 - potential b q z ^ 2| ≤ δ

theorem oscillation (D b : ℕ) (hδ : 0 < δ) :
    ∀ᶠ g in atTop, Oscillation D b g δ := by
  let B := Metric.closedBall (0 : Space) (3 * D)
  have hc : IsCompact B := isCompact_closedBall _ _
  have h1 : Continuous (fun u : Space × Space => potential b u.1 u.2 ^ 2) :=
    (continuous_potential b).pow 2
  obtain ⟨ρ, hρ, h2⟩ := Metric.uniformContinuousOn_iff.mp
    ((hc.prod hc).uniformContinuousOn_of_continuous h1.continuousOn) _ hδ
  have h3 : Tendsto (fun g => 3 * side g) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_side.const_mul 3
  have h4 {p} (hp : Node D b p) : p ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hp.norm
  filter_upwards [h3.eventually_lt_const hρ] with g hg p q y z hp hq hy hz hd hd'
  have h5 := h2 (p,y) ⟨h4 hp, h4 hy⟩ (q,z) ⟨h4 hq, h4 hz⟩ (by
    rw [Prod.dist_eq]
    exact (max_le hd hd').trans_lt hg)
  rw [Real.dist_eq] at h5
  exact h5.le

/-- All points of a fine cell inherit the bounds on its parent. -/
theorem node_refine (hg : g₀ ≤ g) (hU : U ⊆ half D b g₀) :
    ∀ x ∈ refine_cells g₀ g U, ∀ p ∈ room g x, Node D b p := by
  intro x hx p hp
  obtain ⟨v, hv, hx⟩ := mem_biUnion.mp hx
  exact node_room (hU hv) (parts_room hg hx hp)

theorem echo_error (hδ : 0 ≤ δ) (h : Oscillation D b g δ)
    (hU : ∀ x ∈ U, ∀ p ∈ room g x, Node D b p) {y z : Space}
    (hy : Node D b y) (hz : Node D b z) (hd : dist y z ≤ 3 * side g) :
    echo g U z ≠ ∞ ∧ |rays b g U y - (echo g U z).toReal| ≤ size g U * δ := by
  refine region_error (F := fun p => ENNReal.ofReal (‖z - turn p‖⁻¹ ^ 2))
    (C := fun x => potential b (sample g x) y ^ 2) hδ (fun _ => sq_nonneg _) ?_
  intro x hx p hp
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  have hn := hU x hx p hp
  rw [ENNReal.toReal_ofReal (sq_nonneg _),
    ← hn.potential_eq (hz.below.trans (neg_nonpos.mpr (side_pos _).le))]
  exact h _ _ _ _ (hU x hx _ (sample_mem _ _)) hn hy hz (Capacity.room_dist (sample_mem _ _) hp) hd

theorem core_error (hδ : 0 ≤ δ) (h : Oscillation D b g δ)
    (hU : ∀ x ∈ U, ∀ p ∈ room g x, Node D b p) :
    |∑ x ∈ U, side g ^ 3 * rays b g U (sample g x) - (core_square g U).toReal| ≤
      size g U * (size g U * δ) := by
  have h1 (x) (hx : x ∈ U) (p) (hp : p ∈ room g x) :=
    echo_error hδ h hU (hU x hx _ (sample_mem _ _)) (hU x hx p hp)
      (Capacity.room_dist (sample_mem _ _) hp)
  exact (region_error (mul_nonneg (size_nonneg _ _) hδ)
    (fun x => rays_nonneg b g U (sample g x)) h1).2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source
end
