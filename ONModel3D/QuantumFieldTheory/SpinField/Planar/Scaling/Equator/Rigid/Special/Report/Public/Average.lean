module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod

/-! Two independent public parameters share one field sample.
Uniform square bounds allow the order of integration to be chosen
separately from the later passage to the field limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {A Ω : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : A → Ω → ℝ} {X Y : Ω → ℝ} {C D : ℝ}

omit [IsProbabilityMeasure μ] in
theorem square_bound (hx : MemLp X 2 μ ∧ lpNorm X 2 μ ≤ C)
    (hy : MemLp Y 2 μ ∧ lpNorm Y 2 μ ≤ D) :
    (∫ ω, X ω * Y ω ∂μ) ≤ C * D := by
  have he : (∫ ω, X ω * Y ω ∂μ) = ⟪hx.1.toLp X,hy.1.toLp Y⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx.1.coeFn_toLp,hy.1.coeFn_toLp] with ω h₁ h₂
    rw [h₁,h₂,Real.inner_apply,mul_comm]
  rw [he]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans ?_)
  rw [Lp.norm_toLp,Lp.norm_toLp,toReal_eLpNorm,toReal_eLpNorm]
  exact mul_le_mul hx.2 hy.2 lpNorm_nonneg (lpNorm_nonneg.trans hx.2)

omit [IsProbabilityMeasure μ] in
theorem product_bound (hx : MemLp X 2 μ ∧ lpNorm X 2 μ ≤ C)
    (hy : MemLp Y 2 μ ∧ lpNorm Y 2 μ ≤ D) :
    (∫ ω, ‖X ω * Y ω‖ ∂μ) ≤ C * D := by
  simp_rw [Real.norm_eq_abs,abs_mul]
  exact square_bound (X := |X|) (Y := |Y|)
    ⟨hx.1.norm,(lpNorm_abs hx.1.aestronglyMeasurable 2).le.trans hx.2⟩
    ⟨hy.1.norm,(lpNorm_abs hy.1.aestronglyMeasurable 2).le.trans hy.2⟩

theorem average (P : Measure A) [IsProbabilityMeasure P]
    (hf : Measurable (fun z : A × Ω => F z.1 z.2))
    (hg : Measurable (fun z : A × Ω => G z.1 z.2))
    (hF : ∀ a, MemLp (F a) 2 μ ∧ lpNorm (F a) 2 μ ≤ C)
    (hG : ∀ a, MemLp (G a) 2 μ ∧ lpNorm (G a) 2 μ ≤ D) :
    (∫ ω, (∫ a, F a ω ∂P) * (∫ b, G b ω ∂P) ∂μ) =
      ∫ a, ∫ b, ∫ ω, F a ω * G b ω ∂μ ∂P ∂P := by
  let H (p : A × A) (ω : Ω) := F p.1 ω * G p.2 ω
  have hm : Measurable (Function.uncurry H) :=
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

  have hi : Integrable (Function.uncurry H) ((P.prod P).prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Eventually.of_forall fun p => (hF p.1).1.integrable_mul (hG p.2).1
    refine Integrable.of_bound hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (C * D) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact product_bound (hF p.1) (hG p.2)
  refine Eq.trans ?_ (integral_prod _ hi.integral_prod_left)
  refine Eq.trans ?_ (integral_integral_swap hi).symm
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    (integral_prod_mul (fun a => F a ω) (fun b => G b ω)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public
