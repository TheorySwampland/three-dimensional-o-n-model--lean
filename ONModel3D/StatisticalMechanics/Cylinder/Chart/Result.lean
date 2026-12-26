module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Compact
public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Tail
import Mathlib.Tactic

/-! Uniform angular truncation for integrands with Gaussian decay in the distance to the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction FixedCenter.Large.Radial

variable {C b t ε : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Patch.decompose (h : Patch N t) {A : Set (Field N)} (hA : MeasurableSet A)
    (ha : A ⊆ region N L t) {F : Spin N → E} (hf : Integrable F (sphereLaw N)) :
    (∫ s, F s ∂sphereLaw N) = (∫ s in (point L '' region N L t)ᶜ, F s ∂sphereLaw N) +
      (∫ s in point L '' (region N L t \ A), F s ∂sphereLaw N) +
      (∫ s in point L '' A, F s ∂sphereLaw N) := by
  have hm : MeasurableSet (point L '' region N L t) :=
    h.measurable_image measurableSet_ball (Subset.refl _)
  rw [(h.injOn L).image_sdiff, inter_eq_self_of_subset_right ha,
    setIntegral_sdiff (h.measurable_image hA ha) hf.integrableOn (image_mono ha),
    add_assoc, sub_add_cancel, add_comm, integral_add_compl hm hf]

/-- After multiplying by the area and the transverse power of the width, the integral over
the sphere is approximated by the unweighted integral of the ordered turns. The truncation
radius and the threshold on L are independent of the integrand. -/
theorem truncate (N : ℕ+) (hC : 0 ≤ C) (hb : 0 < b) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, B ≤ R → ∀ᶠ L : ℕ+ in atTop,
      ∀ F : Spin N → E, StronglyMeasurable F →
      (∀ s, ‖F s‖ ≤ C * Real.exp (-b * L.val * dist s (north N) ^ 2)) →
      ‖(area N * Real.sqrt L.val ^ (N.val - 1)) • (∫ s, F s ∂sphereLaw N) -
        ∫ a in Metric.closedBall 0 R, F (point L a)‖ < ε := by
  obtain ⟨t, h⟩ := exists_patch N
  have he' : 0 < ε / 4 := by positivity
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((major_tail N C hb).eventually_lt_const he')
  refine ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro R hR
  have hr := hB R ((le_max_right _ _).trans hR)
  filter_upwards [eventually_region N R h.pos, h.exterior (E := E) hC hb he',
    h.compact (E := E) R hC he'] with L hL h₁ h₂
  intro F hm hf
  have hi : Integrable F (sphereLaw N) :=
    (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ (bound hC hb hf))
  have h₃ := (h.tail hC hb hf R).trans hr.le
  rw [h.decompose measurableSet_closedBall hL hi, smul_add, smul_add, add_sub_assoc]
  have hsum := norm_add_le_of_le (norm_add_le_of_le (h₁ F hf).le h₃)
    (h₂ F hm (bound hC hb hf)).le
  exact hsum.trans_lt (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
