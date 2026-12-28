module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann

/-! Cubical sums with a moving integrand. The convergence hypothesis
only compares nearest lattice points to a fixed physical point. In
particular, no continuity of the limiting posterior is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

namespace Quadrature

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)
open Set

def tile (b : Spacing) (x : Point 2) : Site := translationSite b.val x

theorem distance (b : Spacing) (x : Point 2) :
    ‖position b (tile b x) - x‖ ≤ b.val :=
  norm_latticePoint_translationSite_sub_le b.property x

theorem position_tendsto {a : ℕ → Spacing} (ha : Vanishing a) (x : Point 2) :
    Tendsto (fun j => position (a j) (tile (a j) x)) atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun j => distance (a j) x) ha)

theorem integral_tile (b : Spacing) (F : Site → ℝ)
    (hi : Integrable fun x => F (tile b x)) :
    (∫ x, F (tile b x)) = ∑' v, b.val^3 * F v := by
  have hm (z) : MeasurableSet (cell b z) :=
    (measurableSet_singleton z).preimage (measurable_translationSite b)
  have hd : Pairwise (fun v w => Disjoint (cell b v) (cell b w)) :=
    fun _ _ h => pairwiseDisjoint_fiber (tile b) univ (mem_univ _) (mem_univ _) h
  have hu : ⋃ z, cell b z = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨tile b x,rfl⟩⟩
  calc
    _ = ∫ x in ⋃ z, cell b z, F (tile b x) := by rw [hu, Measure.restrict_univ]
    _ = ∑' z, ∫ x in cell b z, F (tile b x) := integral_iUnion hm hd hi.integrableOn
    _ = _ := by
      refine tsum_congr fun z => ?_
      have hc : EqOn (fun x => F (tile b x)) (fun _ => F z) (cell b z) :=
        fun _ hx => congrArg F hx
      rw [setIntegral_congr_fun (hm z) hc, setIntegral_const, Measure.real_def,
        volume_cell, smul_eq_mul]

theorem limit {a : ℕ → Spacing} (ha : Vanishing a) {E : Set (Point 2)}
    (hE : IsCompact E) {C : ℝ} (F : ℕ → Site → ℝ) (G : Point 2 → ℝ)
    (hz : ∀ᶠ j in atTop, ∀ v, position (a j) v ∉ E → F j v = 0)
    (hb : ∀ᶠ j in atTop, ∀ v, ‖F j v‖ ≤ C)
    (hl : ∀ x, Tendsto (fun j => F j (tile (a j) x)) atTop (𝓝 (G x))) :
    Tendsto (fun j => ∑' v, (a j).val ^ 3 * F j v) atTop (𝓝 (∫ x in E, G x)) := by
  obtain ⟨R,_,hR⟩ := hE.isBounded.exists_pos_norm_le
  let L : Set (Point 2) := Metric.closedBall 0 (R+1)
  let U := L.indicator (fun _ => |C|)
  let g (j : ℕ) (x : Point 2) := F j (tile (a j) x)
  have hi : Integrable U :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hm (j) : AEStronglyMeasurable (g j) volume :=
    ((measurable_of_countable (F j)).comp (measurable_translationSite (a j))).aestronglyMeasurable
  have hu : ∀ᶠ j in atTop, ∀ᵐ x ∂volume, ‖g j x‖ ≤ U x := by
    filter_upwards [hz,hb,Tendsto.eventually_le_const zero_lt_one ha] with j hj hj' hs
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ L
    · rw [show U x = |C| from indicator_of_mem hx _]
      exact (hj' _).trans (le_abs_self _)
    have he : position (a j) (tile (a j) x) ∉ E := by
      intro hy
      apply hx
      unfold L
      rw [Metric.mem_closedBall,
        dist_zero_right]
      exact (norm_le_norm_sub_add _ (position (a j) (tile (a j) x))).trans
        (by rw [norm_sub_rev,add_comm R]; exact add_le_add ((distance _ _).trans hs) (hR _ hy))
    rw [show U x = 0 from indicator_of_notMem hx _, show g j x = 0 from hj _ he, norm_zero]
  have he : ∀ x ∉ E, G x = 0 := by
    intro x hx
    have h := (position_tendsto ha x).eventually (hE.isClosed.isOpen_compl.mem_nhds hx)
    refine tendsto_nhds_unique (hl x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h,hz] with j hj hj' using (hj' _ hj).symm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (tendsto_integral_filter_of_dominated_convergence U (Eventually.of_forall hm)
    hu hi (Eventually.of_forall hl)).congr' ?_
  filter_upwards [hu] with j hj using integral_tile _ _ (hi.mono' (hm j) hj)

end Quadrature

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
