module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Wind

/-! The local flux depends only on the constants at the separated
sites. A smooth current is not required: continuity on the free
region and the distributional conservation law there suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff

variable {ι : Type*} {Z : Experiment ι} {s : Marks} {t : ℝ}
    {v w : Fin (s.length+2) → ℝ} {f g : Point 2 → ℝ} {G : Fin 3 → Point 2 → ℝ}
    {x : Point 2}

def Silent (Z : Experiment ι) (s : Marks) (t : ℝ) (G : Fin 3 → Point 2 → ℝ) : Prop :=
  ∀ f : Point 2 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ Z.free s t → work G f = 0

theorem Flat.compact (h : Z.Flat s t v f) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall Z.origin (80*Z.unit)) ?_
  intro x hx
  exact h.outer _ (le_of_not_ge (fun e => hx (Metric.mem_closedBall.mpr e)))

theorem Flat.off (h : Z.Flat s t v f) (hu : 0 < Z.unit)
    (hx : x ∉ Metric.ball Z.origin (90*Z.unit)) : f =ᶠ[𝓝 x] 0 := by
  have hp : 80*Z.unit < dist x Z.origin := by
    rw [Metric.mem_ball,not_lt] at hx
    linarith
  filter_upwards [((continuous_id.dist (continuous_const (y := Z.origin))).tendsto x).eventually_const_lt hp]
    with y hy
  exact h.outer _ hy.le

theorem Flat.stationary (h : Z.Flat s t v f) (hu : 0 < Z.unit)
    (hx : x ∉ Z.free s t) : ∃ a : ℝ, f =ᶠ[𝓝 x] fun _ => a := by
  by_cases he : x ∈ Set.range (Z.site s t)
  · obtain ⟨k,rfl⟩ := he
    exact ⟨_,h.localize k⟩
  exact ⟨0,h.off hu (fun hz => hx ⟨hz,he⟩)⟩

theorem constant_reaction {a : ℝ} (h : f =ᶠ[𝓝 x] fun _ => a)
    (G : Fin 3 → Point 2 → ℝ) : reaction G f x = 0 := by
  simp [reaction,h.fderiv_eq,fderiv_const_apply]

theorem Flat.integrable (h : Z.Flat s t v f) (hu : 0 < Z.unit)
    (hG : ∀ j, ContinuousOn (G j) (Z.free s t)) : Integrable (reaction G f) := by
  have hc : Continuous (reaction G f) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Z.free s t
    · refine tendsto_finsetSum Finset.univ fun j _ => ?_
      have hh := (h.smooth.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := axis (d := 2) j))
      exact (hh.tendsto x).mul ((hG j).continuousAt ((Z.open_free s t).mem_nhds hx))
    obtain ⟨a,ha⟩ := h.stationary hu hx
    refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    exact ha.eventuallyEq_nhds.mono fun _ hy => constant_reaction hy G
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall Z.origin (90*Z.unit)) fun x hx => ?_)
  exact constant_reaction (a := 0) (h.off hu (fun hz => hx (Metric.ball_subset_closedBall hz))) G

theorem Flat.compare (h : Z.Flat s t v f) (h' : Z.Flat s t v g)
    (hu : 0 < Z.unit) (hG : ∀ j, ContinuousOn (G j) (Z.free s t))
    (hs : Z.Silent s t G) : work G f = work G g := by
  have hd : tsupport (f-g) ⊆ Z.free s t := by
    intro x hx
    by_contra hn
    apply (show x ∉ tsupport (f-g) from ?_) hx
    rw [notMem_tsupport_iff_eventuallyEq]
    by_cases he : x ∈ Set.range (Z.site s t)
    · obtain ⟨k,rfl⟩ := he
      filter_upwards [h.localize k,h'.localize k] with z hz hz'
      rw [Pi.sub_apply,hz,hz',sub_self,Pi.zero_apply]
    have ho := fun h => hn ⟨h,he⟩
    filter_upwards [h.off hu ho,h'.off hu ho] with z hz hz'
    rw [Pi.sub_apply,hz,hz',sub_self,Pi.zero_apply]
  refine sub_eq_zero.mp ?_
  rw [work,work,← integral_sub (h.integrable hu hG) (h'.integrable hu hG)]
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
    (hs _ (h.smooth.sub h'.smooth) (h.compact.sub h'.compact) hd)
  simp only [reaction,fderiv_fun_sub (h.smooth.differentiable (by simp) x)
    (h'.smooth.differentiable (by simp) x),sub_apply,sub_mul,
    Finset.sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
