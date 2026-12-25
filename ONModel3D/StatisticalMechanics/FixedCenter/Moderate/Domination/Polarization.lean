module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Envelope

/-! Reflection inequality for the partition function with a table of labels at the ends of
the edges, section 2 of research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory

variable {V E B X Ω : Type} [Fintype V] [Fintype E] [MeasurableSpace X] [MeasurableSpace Ω]
  (γ : Measure Ω) (φ : B → X → Ω → ℝ) (w : X → ℝ) (site : E × Bool → V) (μ : Measure X)

/-- The partition function with a table of labels at the ends of the edges. -/
def total (t : E × Bool → B) : ℝ :=
  ∫ σ, (∏ e, bond γ φ site t σ e) * ∏ v, w (σ v) ∂Measure.pi fun _ : V => μ

namespace Mirror

variable {site} (M : Mirror site)

/-- The integral of one side. -/
def side (t : E × Bool → B) (ω : E → Ω) : ℝ :=
  ∫ σ, M.half γ φ w t σ ω ∂Measure.pi fun _ : V => μ

open Classical in
omit [Fintype V] [Fintype E] in
/-- The table read at the lower ends and their mirror images. -/
def low (t : E × Bool → B) (d : E × Bool) : B := if M.lower (site d) then t d else t (M.dart d)

omit [Fintype V] [Fintype E] in
theorem low_dart (t : E × Bool → B) : M.low t ∘ M.dart = M.low t := by
  funext d
  by_cases h : M.lower (site d) <;>
    simp [low, M.site_dart, M.lower_flip, h, M.dart_dart]

omit [MeasurableSpace X] in
theorem half_low (t : E × Bool → B) : M.half γ φ w (M.low t) = M.half γ φ w t := by
  classical
  have h1 (σ : V → X) (e : E) : M.inner γ φ (M.low t) σ e = M.inner γ φ t σ e := by
    unfold inner
    split
    · rename_i h
      simp only [bond, low, h.1, h.2, ite_true]
    · rfl
  have h2 (σ : V → X) (e : E) : M.feature φ (M.low t) σ e = M.feature φ t σ e := by
    funext x
    unfold feature
    split_ifs with h0 h1 h1
    · rfl
    · simp only [low, h0, ite_true]
    · simp only [low, h1, ite_true]
    · rfl
  funext σ ω
  simp only [half, h1, h2]

variable {γ φ w} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {D : Ω → ℝ}
  (hφ : Enveloped γ φ D) (hw : Measurable w) {W : ℝ} (hW : 1 ≤ W) (hwW : ∀ x, |w x| ≤ W)
include hφ hw hW hwW

theorem integrable_side (t s : E × Bool → B) :
    Integrable (fun ω => M.side γ φ w μ t ω * M.side γ φ w μ s ω)
      (Measure.pi fun _ : E => γ) := by
  have hc : 0 ≤ cap E V γ D W := by
    have := mass_nonneg γ D
    unfold cap
    positivity
  have hm (t : E × Bool → B) : Measurable (M.side γ φ w μ t) :=
    (hφ.measurable_half M hw t).stronglyMeasurable.integral_prod_left'.measurable
  have hb (t : E × Bool → B) (ω : E → Ω) :
      |M.side γ φ w μ t ω| ≤ cap E V γ D W * ∏ e, D (ω e) := by
    rw [side, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun σ => ?_)).trans_eq
      ((congrArg _ probReal_univ).trans (mul_one _))
    exact hφ.abs_half_le M hW hwW t σ ω
  refine (hφ.integrable_prod.const_mul (cap E V γ D W ^ 2)).mono'
    ((hm t).mul (hm s)).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (hb t ω) (hb s ω) (abs_nonneg _) (mul_nonneg hc
    (Finset.prod_nonneg fun e _ => zero_le_one.trans (hφ.one_le _)))).trans_eq ?_
  ring

theorem total_eq (t : E × Bool → B) :
    total γ φ w site μ t =
      ∫ ω, M.side γ φ w μ t ω * M.side γ φ w μ (t ∘ M.dart) ω ∂Measure.pi fun _ : E => γ := by
  have hc : 0 ≤ cap E V γ D W := by
    have := mass_nonneg γ D
    unfold cap
    positivity
  let F (σ : V → X) (ω : E → Ω) :=
    M.half γ φ w t σ ω * M.half γ φ w (t ∘ M.dart) (σ ∘ M.flip) ω
  have hf : Measurable fun z : (V → X) × (E → Ω) => (z.1 ∘ M.flip, z.2) :=
    (Measurable.of_eval fun v => (measurable_pi_apply (M.flip v)).comp measurable_fst).prodMk
      measurable_snd
  have hF : Integrable F.uncurry
      ((Measure.pi fun _ : V => μ).prod (Measure.pi fun _ : E => γ)) := by
    refine ((hφ.integrable_prod (E := E)).comp_snd (Measure.pi fun _ : V => μ)
      |>.const_mul (cap E V γ D W ^ 2)).mono'
      ((hφ.measurable_half M hw t).mul ((hφ.measurable_half M hw _).comp hf)).aestronglyMeasurable
      (.of_forall fun z => ?_)
    change ‖M.half γ φ w t z.1 z.2 * M.half γ φ w (t ∘ M.dart) (z.1 ∘ M.flip) z.2‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hφ.abs_half_le M hW hwW _ _ _) (hφ.abs_half_le M hW hwW _ _ _)
      (abs_nonneg _) (mul_nonneg hc
      (Finset.prod_nonneg fun e _ => zero_le_one.trans (hφ.one_le _)))).trans_eq ?_
    ring
  simp only [total, M.weight_eq γ φ w t]
  refine (integral_integral_swap hF).trans (integral_congr_ae (.of_forall fun ω => ?_))
  have hd : DependsOn (fun σ : V → X => M.half γ φ w (t ∘ M.dart) (σ ∘ M.flip) ω)
      {v | ¬ M.lower v} := fun σ τ h =>
    M.half_dependsOn γ φ w (t ∘ M.dart) ω fun v hv => h _ (by
      change ¬ M.lower (M.flip v)
      rw [M.lower_flip, not_not]
      exact hv)
  refine (integral_split μ M.lower (M.half_dependsOn γ φ w t ω) hd).trans ?_
  rw [integral_reindex μ M.flip fun σ => M.half γ φ w (t ∘ M.dart) σ ω]
  rfl

theorem two_total_le (t : E × Bool → B) :
    2 * total γ φ w site μ t ≤
      total γ φ w site μ (M.low t) + total γ φ w site μ (M.low (t ∘ M.dart)) := by
  have hs (t : E × Bool → B) : M.side γ φ w μ (M.low t) = M.side γ φ w μ t := by
    funext ω
    simp only [side, M.half_low]
  simp only [M.total_eq μ hφ hw hW hwW, M.low_dart, hs]
  rw [← integral_const_mul, ← integral_add (M.integrable_side μ hφ hw hW hwW _ _)
    (M.integrable_side μ hφ hw hW hwW _ _)]
  refine integral_mono ((M.integrable_side μ hφ hw hW hwW _ _).const_mul _)
    ((M.integrable_side μ hφ hw hW hwW _ _).add (M.integrable_side μ hφ hw hW hwW _ _))
    fun ω => ?_
  dsimp only
  nlinarith [sq_nonneg (M.side γ φ w μ t ω - M.side γ φ w μ (t ∘ M.dart) ω)]

end Mirror

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
