module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Mirror
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Split

/-! Measurability and bounds of the two sides of a mirror, for features with one common
square-integrable bound, section 2 of research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory

variable {V E B X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Measurable features with one common square-integrable bound. -/
structure Enveloped (γ : Measure Ω) (φ : B → X → Ω → ℝ) (D : Ω → ℝ) : Prop where
  measurable : ∀ p, Measurable (Function.uncurry (φ p))
  measurable_bound : Measurable D
  one_le : ∀ ω, 1 ≤ D ω
  integrable : Integrable (fun ω => D ω * D ω) γ
  le : ∀ p x ω, |φ p x ω| ≤ D ω

variable {γ : Measure Ω} {φ : B → X → Ω → ℝ} {D : Ω → ℝ}
  (hφ : Enveloped γ φ D)

theorem mass_nonneg (γ : Measure Ω) (D : Ω → ℝ) : 0 ≤ ∫ ω, D ω * D ω ∂γ :=
  integral_nonneg fun ω => mul_self_nonneg (D ω)

include hφ

theorem Enveloped.abs_kernel_le (p q : B) (x y : X) :
    |kernel γ φ p q x y| ≤ ∫ ω, D ω * D ω ∂γ := by
  refine (norm_integral_le_of_norm_le (f := fun ω => φ p x ω * φ q y ω) hφ.integrable
    (.of_forall fun ω => ?_)).trans_eq rfl
  rw [norm_mul]
  exact mul_le_mul (hφ.le p x ω) (hφ.le q y ω) (norm_nonneg _)
    (zero_le_one.trans (hφ.one_le ω))

theorem Enveloped.measurable_kernel [SFinite γ] (p q : B) :
    Measurable fun z : X × X => kernel γ φ p q z.1 z.2 := by
  have h : Measurable fun z : (X × X) × Ω => φ p z.1.1 z.2 * φ q z.1.2 z.2 :=
    ((hφ.measurable p).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((hφ.measurable q).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

variable {site : E × Bool → V} (M : Mirror site) [Fintype V] [Fintype E]
  {w : X → ℝ} (hw : Measurable w) {W : ℝ} (hW : 1 ≤ W) (hwW : ∀ x, |w x| ≤ W)

omit [Fintype V] [Fintype E] in
theorem Enveloped.measurable_bond [SFinite γ] (t : E × Bool → B) (e : E) :
    Measurable fun σ : V → X => bond γ φ site t σ e :=
  (hφ.measurable_kernel (t (e, false)) (t (e, true))).comp
    (f := fun σ : V → X => (σ (site (e, false)), σ (site (e, true))))
    ((measurable_pi_apply (site (e, false))).prodMk (measurable_pi_apply (site (e, true))))

include hw in
theorem Enveloped.measurable_half [SFinite γ] (t : E × Bool → B) :
    Measurable fun z : (V → X) × (E → Ω) => M.half γ φ w t z.1 z.2 := by
  classical
  unfold Mirror.half
  refine ((Finset.measurable_prod _ fun e _ => ?_).mul
    (Finset.measurable_prod _ fun v _ => ?_)).mul (Finset.measurable_prod _ fun e _ => ?_)
  · unfold Mirror.inner
    split
    · exact (hφ.measurable_bond t e).comp measurable_fst
    · exact measurable_const
  · split
    · exact hw.comp ((measurable_pi_apply v).comp measurable_fst)
    · exact measurable_const
  · have h (b : Bool) : Measurable fun z : (V → X) × (E → Ω) =>
        φ (t (e, b)) (z.1 (site (e, b))) (z.2 e) :=
      (hφ.measurable (t (e, b))).comp
        (f := fun z : (V → X) × (E → Ω) => (z.1 (site (e, b)), z.2 e))
        (((measurable_pi_apply _).comp measurable_fst).prodMk
          ((measurable_pi_apply e).comp measurable_snd))
    unfold Mirror.feature
    split_ifs
    · exact measurable_const
    · exact h false
    · exact h true
    · exact measurable_const

/-- The constant in the bound of one side. -/
def cap (E V : Type) [Fintype E] [Fintype V] (γ : Measure Ω) (D : Ω → ℝ) (W : ℝ) : ℝ :=
  (∏ _e : E, (1 + ∫ ω, D ω * D ω ∂γ)) * ∏ _v : V, W

include hW hwW in
theorem Enveloped.abs_half_le (t : E × Bool → B) (σ : V → X) (ω : E → Ω) :
    |M.half γ φ w t σ ω| ≤ cap E V γ D W * ∏ e, D (ω e) := by
  classical
  have hm := mass_nonneg γ D
  rw [Mirror.half, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod, cap]
  refine mul_le_mul (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e _ => ?_)
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => ?_)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => by linarith))
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e _ => ?_)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · unfold Mirror.inner
    split
    · exact (hφ.abs_kernel_le _ _ _ _).trans (by linarith)
    · simpa using hm
  · split
    · exact hwW _
    · simpa using hW
  · unfold Mirror.feature
    split_ifs
    · simpa using hφ.one_le _
    · exact hφ.le _ _ _
    · exact hφ.le _ _ _
    · simpa using hφ.one_le _

theorem Enveloped.integrable_prod [SigmaFinite γ] :
    Integrable (fun ω : E → Ω => (∏ e, D (ω e)) * ∏ e, D (ω e)) (Measure.pi fun _ : E => γ) := by
  simp only [← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (f := fun _ ω => D ω * D ω) fun _ => hφ.integrable

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
