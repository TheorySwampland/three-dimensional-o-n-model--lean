module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

/-! Derivation of regular chart data from analytic germs and the actual
finite-arc test in one reserve space. No arc orders for the errors,
coordinate series, analytic quotients or path estimates are assumed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V H σ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {l : Filter σ} {α : ι →₀ ℕ} {b : (ι → ℝ) → H} {L : ℝ}
    {P : V →L[ℝ] E} {J : X →L[ℝ] E} {R : ∀ η, V →L[ℝ] T η}

section

variable {Z : (ι → ℝ) → V} {f : (ι → ℝ) → X} {W : (ι → ℝ) → E →L[ℝ] V}
    {D : (ι → ℝ) → E →L[ℝ] E} {h : (ι → ℝ) → H}

theorem ArcTest.regular (ht : ArcTest l P J Z f W D) (hr : Restricts P R)
    (hz : AnalyticAt ℝ Z 0) (hf : AnalyticAt ℝ f 0)
    (hw : AnalyticAt ℝ W 0) (hd : AnalyticAt ℝ D 0)
    (hα : α ≠ 0) (hb : ContinuousAt b 0) (hn : b 0 ≠ 0)
    (he : h =ᶠ[𝓝 0] fun y => mono α y • b y)
    (hL : 0 ≤ L) (hl : ∀ᶠ y in 𝓝 0, ‖h y‖ ≤ L * ‖f y‖ ∧ ‖f y‖ ≤ L * ‖h y‖) :
    ∃ r K, Regular l (reserve P J R Z f W D) h α r K := by
  let φ := fun z => P (Z z - Z 0)
  have hφ : AnalyticAt ℝ φ 0 := (P.analyticAt _).comp (hz.sub analyticAt_const)
  have hg := (J.analyticAt _).comp hf
  obtain ⟨s, c, hc⟩ := principal_of_germ hα hb hn he
  obtain ⟨Y, hY⟩ := convergent_of_analytic (analytic_form hφ hz hw)
  obtain ⟨g, hg'⟩ := convergent_of_analytic (analytic_form hφ hg hd)
  have hs : ∀ᶠ z in 𝓝 (0 : ι → ℝ),
      ContDiffAt ℝ 1 φ z ∧ ‖fderiv ℝ φ z‖ ≤ ‖fderiv ℝ φ 0‖ + 1 ∧
      ‖f z‖ ≤ L * ‖h z‖ ∧ ContDiffAt ℝ 1 (J ∘ f) z ∧ ContinuousAt D z ∧
      ContDiffAt ℝ 1 Z z ∧ ContinuousAt W z ∧ ‖Z z‖ ≤ ‖Z 0‖ + 1 := by
    filter_upwards [hφ.eventually_analyticAt, hφ.fderiv.continuousAt.norm.tendsto.eventually_le_const
      (lt_add_one _), hl, hg.eventually_analyticAt, hd.eventually_continuousAt,
      hz.eventually_analyticAt, hw.eventually_continuousAt,
      hz.continuousAt.norm.tendsto.eventually_le_const (lt_add_one _)] with z hp h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨hp.contDiffAt, h₁, h₂.2, h₃.contDiffAt, h₄, h₅.contDiffAt, h₆, h₇⟩
  obtain ⟨u, hu, hu'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hs
  obtain ⟨r, hy, hg'', hm⟩ := (hY.and (hg'.and
    ((eventually_le_nhds (lt_min hc.radius hu)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨K, h₁, h₂⟩ := exists_ge_ge (max c (max L (‖fderiv ℝ φ 0‖ + 1)))
    (max (‖Z 0‖ + 1) (max (factor Y r α 0) (factor g r α 1)))
  simp only [max_le_iff] at h₁ h₂
  have hh := hc.weaken hy.radius (hm.trans (min_le_left _ _)) h₁.1
  have hread := ht.reads hz hf hw hd (φ := φ) .rfl hh hL hl hy hg''
  refine ⟨r, K, regular_of_reserve (φ := φ) rfl hh hr ?_ hy hg'' h₂.2.1 h₂.2.2 hread⟩
  intro z hz'
  obtain ⟨hp, hd', hf', hg₀, hD, hZ, hW, hZ'⟩ := hu' (show z ∈ Metric.closedBall (0 : ι → ℝ) u by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz'.trans (hm.trans (min_le_right _ _)))
  exact ⟨hp, hd'.trans h₁.2.2, hf'.trans (mul_le_mul_of_nonneg_right h₁.2.1 (norm_nonneg _)),
    hg₀, hD, hZ, hW, hZ'.trans h₂.1⟩

end

/-- The hypotheses on the table, the fields and the analytic substitute
live in the original letter coordinates. Only the monomial identity
uses the resolution map π. -/
theorem ArcTest.chart {Z : X → V} {f : X → X} {W : X → E →L[ℝ] V}
    {D : X → E →L[ℝ] E} {h : X → H} {π : (ι → ℝ) → X}
    (ht : ArcTest l P J Z f W D) (hr : Restricts P R)
    (hz : AnalyticAt ℝ Z 0) (hf : AnalyticAt ℝ f 0)
    (hw : AnalyticAt ℝ W 0) (hd : AnalyticAt ℝ D 0)
    (hL : 0 ≤ L) (hl : ∀ᶠ x in 𝓝 0, ‖h x‖ ≤ L * ‖f x‖ ∧ ‖f x‖ ≤ L * ‖h x‖)
    (hπ : AnalyticAt ℝ π 0) (h₀ : π 0 = 0)
    (hα : α ≠ 0) (hb : ContinuousAt b 0) (hn : b 0 ≠ 0)
    (he : (h ∘ π) =ᶠ[𝓝 0] fun y => mono α y • b y) :
    ∃ r K, Regular l (reserve P J R (Z ∘ π) (f ∘ π) (W ∘ π) (D ∘ π)) (h ∘ π) α r K := by
  have hπ' := hπ.continuousAt.tendsto
  rw [h₀] at hπ'
  exact (ht.pullback hπ h₀).regular hr (hz.comp_of_eq hπ h₀) (hf.comp_of_eq hπ h₀)
    (hw.comp_of_eq hπ h₀) (hd.comp_of_eq hπ h₀) hα hb hn he hL (hπ'.eventually hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
