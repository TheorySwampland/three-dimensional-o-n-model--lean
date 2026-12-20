module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Penalty

/-! Uniform error in a variational maximum, continuity/sphere.md, lines 41–46.
The error is uniform in the state and may depend on the field parameter. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Filter Set
open scoped Topology

variable {Ω ι : Type*} [Nonempty Ω]

theorem abs_sSup_range_sub_le {f g : Ω → ℝ} {d : ℝ}
    (hg : BddAbove (range g)) (he : ∀ x, |f x - g x| ≤ d) :
    |sSup (range f) - sSup (range g)| ≤ d := by
  have hu (x : Ω) : f x ≤ d + sSup (range g) :=
    (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (he x)).1).trans
      (add_le_add le_rfl (le_csSup hg (mem_range_self x)))
  have hf : BddAbove (range f) := ⟨_, forall_mem_range.mpr hu⟩
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (ciSup_le hu), ?_⟩
  refine sub_le_iff_le_add.mpr (ciSup_le (f := g) fun x => ?_)
  exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (he x)).2).trans
    (add_le_add le_rfl (le_csSup hf (mem_range_self x)))

theorem tendsto_sSup_range {l : Filter ι} {f : ι → Ω → ℝ} {g : Ω → ℝ} {d : ι → ℝ}
    (hg : BddAbove (range g)) (hd : Tendsto d l (𝓝 0))
    (he : ∀ᶠ i in l, ∀ x, |f i x - g x| ≤ d i) :
    Tendsto (fun i => sSup (range (f i))) l (𝓝 (sSup (range g))) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd)
  filter_upwards [he] with i hi
  rw [Real.dist_eq]
  exact abs_sSup_range_sub_le hg hi

theorem concaveOn_sSup_range {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → Ω → ℝ} {g : ℝ → Ω → ℝ}
    (hc : ∀ᶠ i in l, ConcaveOn ℝ (Ioi 0) (fun t => sSup (range (F i t))))
    (hg : ∀ t, 0 < t → BddAbove (range (g t)))
    (he : ∀ t, 0 < t → ∃ d : ι → ℝ, Tendsto d l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ x, |F i t x - g t x| ≤ d i) :
    ConcaveOn ℝ (Ioi 0) (fun t => sSup (range (g t))) := by
  refine concaveOn_of_tendsto hc fun t ht => ?_
  obtain ⟨d, hd, h⟩ := he t ht
  exact tendsto_sSup_range (f := fun i => F i t) (hg t ht) hd h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
