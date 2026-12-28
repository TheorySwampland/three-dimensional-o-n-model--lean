module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Diagonal

/-!
# Moving representatives and all mixed differences

A dense set of Cauchy sequences suffices for convergence at every
separated configuration. The same subsequence then works for every
difference order and for every moving representative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff
open TopologicalSpace


variable {m : ℕ} {a : ℕ → Spacing} {F : ℕ → (Fin m → Site) → ℝ} {y : Config 2 m}

/-- Cauchy readings along the chosen dense sequence. -/
def OnDense (a : ℕ → Spacing) (F : ℕ → (Fin m → Site) → ℝ) : Prop :=
  ∀ r, Function.Injective (denseSeq (Config 2 m) r) →
    CauchySeq (atPoint a F (denseSeq (Config 2 m) r))

theorem OnDense.cauchy (hc : OnDense a F) (h : HasCharts a F) (ha : Vanishing a)
    (hy : Function.Injective y) : CauchySeq (atPoint a F y) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, he⟩ := oscillation h hy hε'
  obtain ⟨r, hr, hi⟩ := (denseRange_denseSeq (Config 2 m)).exists_mem_open
    (isOpen_ball.inter (isOpen_injective_config m)) ⟨y, mem_ball_self hδ, hy⟩
  let v := denseSeq (Config 2 m) r
  have he' : ∀ᶠ k in atTop, dist (atPoint a F y k) (atPoint a F v k) < ε / 3 := by
    filter_upwards [he, (representatives ha y).eventually (ball_mem_nhds y hδ),
      (representatives ha v).eventually (isOpen_ball.mem_nhds hr)] with k hk h₁ h₂
    exact hk _ _ h₁ h₂
  obtain ⟨M, hM⟩ := eventually_atTop.mp he'
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc r hi) _ hε'
  refine ⟨max M N, fun i hi j hj =>
    (dist_triangle4 _ (atPoint a F v i) (atPoint a F v j) _).trans_lt ?_⟩
  have h₁ := hM i ((le_max_left _ _).trans hi)
  have h₂ := hN i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  have h₃ := hM j ((le_max_left _ _).trans hj)
  rw [dist_comm] at h₃
  exact (add_lt_add (add_lt_add h₁ h₂) h₃).trans_eq (by ring)

/-- The limit is used only at injective configurations. -/
def pointLimit (a : ℕ → Spacing) (F : ℕ → (Fin m → Site) → ℝ)
    (y : Config 2 m) : ℝ := limUnder atTop (atPoint a F y)

theorem OnDense.moving (hc : OnDense a F) (h : HasCharts a F) (ha : Vanishing a)
    {β : ℕ → ℕ} (hβ : Tendsto β atTop atTop) (x : ℕ → Fin m → Site)
    (hy : Function.Injective y)
    (hx : Tendsto (fun k => position (a (β k)) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => F (β k) (x k)) atTop (𝓝 (pointLimit a F y)) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (hc.cauchy h ha hy)
  rw [pointLimit, hv.limUnder_eq]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, he⟩ := oscillation h hy (half_pos hε)
  filter_upwards [hβ.eventually he, hx.eventually (ball_mem_nhds y hδ),
    ((representatives ha y).comp hβ).eventually (ball_mem_nhds y hδ),
    Metric.tendsto_nhds.mp (hv.comp hβ) _ (half_pos hε)] with k hk h₁ h₂ h₃
  exact (dist_triangle _ (atPoint a F y (β k)) _).trans_lt
    ((add_lt_add (hk _ _ h₁ h₂) h₃).trans_eq (add_halves ε))

theorem OnDense.analytic (hc : OnDense a F) (h : HasCharts a F) (ha : Vanishing a)
    (hy : Function.Injective y) : AnalyticAt ℝ (pointLimit a F) y :=
  h.analyticAt (fun v => ⟨fun k => Stencil.site (a k) ∘ v, representatives ha v⟩)
    (fun x _ hw hx => hc.moving h ha tendsto_id x hw hx) hy

theorem OnDense.differences (hc : OnDense a F) (h : HasCharts a F) (ha : Vanishing a)
    {β : ℕ → ℕ} (hβ : Tendsto β atTop atTop) (I : List (Fin m × Fin 3)) :
    Converges (a ∘ β) (F ∘ β) I 1 (derivatives I (pointLimit a F)) := by
  have h₀ : Converges (a ∘ β) (F ∘ β) [] 1 (pointLimit a F) := by
    intro x y hy hx
    rw [one_mul]
    exact hc.moving h ha hβ x hy hx
  exact h₀.all (ha.comp hβ)
    (fun _ hw => (hc.analytic h ha hw).contDiffAt.contDiffWithinAt)
    (fun _ _ => (reindex_charts h hβ).locallyBounded (ha.comp hβ) _) I

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
