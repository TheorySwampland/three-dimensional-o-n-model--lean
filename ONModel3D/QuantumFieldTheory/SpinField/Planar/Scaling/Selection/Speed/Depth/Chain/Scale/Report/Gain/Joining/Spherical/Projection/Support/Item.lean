module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Column

/-! Price a column by summing the costs of its individual registered
terms. Different terms are allowed to share the same destination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X Y : Type*} [Fintype X] [Fintype Y]
    {G : Finset X → Type*} {H : Finset Y → Type*}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]
    [∀ s, NormedAddCommGroup (H s)] [∀ s, NormedSpace ℝ (H s)]
    {c : Canvas X} {d : Canvas Y}
    (A : ↥(c.space ℝ G) →L[ℝ] ↥(d.space ℝ H))
    {D : ℝ} {N : Y → Finset X}

variable {I : Type*} {t : Finset X} {x : G t}

omit [Fintype X] [Fintype Y] in
theorem registered (j : Finset I) (p : I → Finset Y) (a : ∀ i, H (p i))
    (ha : A (c.inject ℝ G t x) = ∑ i ∈ j, d.inject ℝ H (p i) (a i))
    (hb : ∑ i ∈ j, ‖a i‖ ≤ D * ‖x‖)
    (hl : ∀ i ∈ j, ∀ y ∈ p i, ∃ z ∈ t, z ∈ N y) :
    Column A N D t x := by
  constructor
  · refine le_trans (b := ∑ s ∈ d.live, ∑ i ∈ j,
      ‖d.atSet ℝ H s (d.inject ℝ H (p i) (a i))‖) ?_ ?_
    · refine sum_le_sum fun s _ => ?_
      rw [amount,ha,map_sum]
      exact norm_sum_le _ _
    rw [sum_comm]
    refine le_trans (sum_le_sum fun i _ => ?_) hb
    by_cases h : p i ∈ d.live
    · rw [sum_eq_single_of_mem (p i) h,d.at_inject ℝ H _ h]
      intro s _ hs
      rw [d.at_other ℝ H hs,norm_zero]
    rw [sum_eq_zero]
    · exact norm_nonneg _
    intro s hs
    rw [d.at_other ℝ H (show s ≠ p i from fun h' => h (h' ▸ hs)),norm_zero]
  intro s _ hs y hy
  by_contra he
  apply hs
  rw [amount,ha,map_sum,sum_eq_zero,norm_zero]
  intro i hi
  refine d.at_other ℝ H ?_ _
  exact fun h => he (hl i hi y (h ▸ hy))

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
