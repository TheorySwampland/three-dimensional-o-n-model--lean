module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Sum

/-! Bound the sum of all registered columns without a factor for
the total number of supports at this level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


open Reference Finset
open Projection (Canvas)
open scoped Classical

variable {X Y J : Type} [Fintype X] [Fintype Y]
    {c : Canvas X} {d : Canvas Y}
    {G : Finset X → Type} [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {H : Finset Y → Type} [∀ s, NormedAddCommGroup (H s)] [∀ s, NormedSpace ℂ (H s)]

theorem columns (d : Canvas Y) {f : Finset X → Finset J} {p : J → Finset Y}
    {N : Y → Finset X} {D R : ℝ} (hD : 0 ≤ D)
    (hr : 0 ≤ R) (hn : ∀ y, ((N y).card:ℝ) ≤ R)
    (hs : ∀ s ∈ c.live, ∀ j ∈ f s, p j ∈ d.live)
    (hh : ∀ s ∈ c.live, ∀ j ∈ f s, ∀ t ∈ p j, ∃ x ∈ N t, x ∈ s)
    (v : ∀ j, H (p j)) (z : ↥(c.space ℂ G))
    (hv : ∀ s ∈ c.live, ∑ j ∈ f s, ‖v j‖ ≤ D * ‖c.atSet ℂ G s z‖) :
    ‖∑ i ∈ c.live, column d f p v i‖ ≤ R * (D * ‖z‖) := by
  have hi := mul_nonneg hD (norm_nonneg z)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr hi)).mpr
  intro y
  rw [map_sum,Finset.sum_apply]
  let U := c.live.filter fun i => ∃ x ∈ N y, x ∈ i
  refine (norm_sum_le _ _).trans ?_
  change (∑ i ∈ c.live, ‖(column d f p v i).val y‖) ≤ _
  rw [← sum_subset (show U ⊆ c.live from filter_subset _ _) (fun i h h' =>
    column_off (d := d) (v := v) (hh i h) fun he => h' (mem_filter.mpr ⟨h,he⟩))]
  refine (sum_le_sum fun i hi => (column_on (hs i (mem_filter.mp hi).1) v y).trans
    (hv i (mem_filter.mp hi).1)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hn y) hi)
  refine Gas.volume (fun _ => mul_nonneg hD (norm_nonneg _)) U (N y) id
    (fun i hi => (mem_filter.mp hi).2) ?_
  intro x _
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (show U ⊆ c.live from filter_subset _ _))
    (fun _ _ _ => mul_nonneg hD (norm_nonneg _))) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (c.root_bound ℂ G z x) hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
