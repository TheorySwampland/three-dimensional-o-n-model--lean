module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Entropy

/-!
# Recovery of a bounded interior prediction from a nearly sufficient report
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

variable {Ω B G D : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace G] [MeasurableSpace D]
    {P : Measure (Ω × B)} {μ : Measure Ω} {π : Measure B} {γ : Measure G}
    {y : Ω × G → D}

open Gap.Report (Test)

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace B] [Nonempty B]
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {H S : Ω → ℝ} {f : B → ℝ} {q : D → ℝ}

def mean (γ : Measure G) (y : Ω × G → D) (q : D → ℝ) : Ω → ℝ :=
  fun ω => ∫ ξ, q (y (ω,ξ)) ∂γ

def estimate (P : Measure (Ω × B)) (γ : Measure G) (y : Ω × G → D) (f : B → ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure γ] : D → ℝ :=
  fun z => ∫ b, f b ∂condDistrib Prod.snd Prod.fst (joint P γ y) z

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem mean_test (γ : Measure G) [IsProbabilityMeasure γ] (hy : Measurable y)
    (hq : Test q 1) : Test (mean γ y q) 1 := by
  refine ⟨(hq.comp hy).1.stronglyMeasurable.integral_prod_right'.measurable, fun ω => ?_⟩
  exact ((hq.comp hy).comp (measurable_const.prodMk measurable_id)).mean γ

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem estimate_test (P : Measure (Ω × B)) (γ : Measure G)
    [IsProbabilityMeasure P] [IsProbabilityMeasure γ]
    (y : Ω × G → D) (hf : Test f 1) : Test (estimate P γ y f) 1 :=
  hf.averaged _

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace B] [Nonempty B] in
private theorem total_integral (P : Measure (Ω × B)) (γ : Measure G)
    [IsProbabilityMeasure P] [IsProbabilityMeasure γ]
    (hy : Measurable y) (hH : Test H 2) (hf : Test f 1) :
    (∫ u, H u.2 * f u.1.2 ∂total P γ y) = ∫ u, H u.1 * f u.2 ∂P := by
  have hm : Measurable (fun p : (Ω × B) × G => (observe y p, p.1.1)) :=
    (measurable_observe hy).prodMk measurable_fst.fst
  have hu : Test (fun u : (D × B) × Ω => H u.2 * f u.1.2) (2*1) :=
    (hH.comp measurable_snd).mul (hf.comp measurable_fst.snd)
  rw [total, integral_map hm.aemeasurable hu.1.aestronglyMeasurable]
  change (∫ u, H u.1.1 * f u.1.2 ∂P.prod γ) = _
  rw [integral_fun_fst (fun p : Ω × B => H p.1 * f p.2), probReal_univ, one_smul]


private theorem reverse_integral (γ : Measure G) [IsProbabilityMeasure γ]
    (hy : Measurable y) (hp : P.fst = μ) (hH : Test H 2) (hf : Test f 1) :
    (∫ u, H u.2 * f u.1.2 ∂(joint P γ y ⊗ₘ reverse μ γ y)) =
      ∫ ω, H ω * mean γ y (estimate P γ y f) ω ∂μ := by
  let w : D → ℝ := fun z => ∫ ω, H ω ∂condDistrib Prod.fst y (μ.prod γ) z
  have hw : Test w 2 := hH.averaged _
  have hq := estimate_test P γ y hf
  have hu : Test (fun u : (D × B) × Ω => H u.2 * f u.1.2) (2*1) :=
    (hH.comp measurable_snd).mul (hf.comp measurable_fst.snd)
  have he : (∫ u, f u.2 * w u.1 ∂joint P γ y) =
      ∫ z, estimate P γ y f z * w z ∂(μ.prod γ).map y := by
    rw [Gap.Report.disintegrate measurable_snd measurable_fst hf hw,
      ← joint_fst γ hy hp]
    rfl
  have ho := Gap.Report.disintegrate (μ := μ.prod γ) measurable_fst hy hH hq
  have hv : Test (fun p : Ω × G => H p.1 * estimate P γ y f (y p)) (2*1) :=
    (hH.comp measurable_fst).mul (hq.comp hy)
  rw [integral_prod _ (hv.integrable _)] at ho
  simp only [integral_const_mul] at ho
  rw [Measure.integral_compProd (hu.integrable _)]
  simp only [reverse, Kernel.comap_apply, integral_mul_const]
  unfold mean
  rw [ho]
  refine Eq.trans (b := ∫ u, f u.2 * w u.1 ∂joint P γ y) ?_ (he.trans ?_)
  · exact integral_congr_ae (.of_forall fun u => mul_comm (w u.1) _)
  · exact integral_congr_ae (.of_forall fun z => mul_comm _ (w z))


/-- A bounded prediction of the marked variable, before introducing
the fresh observation noise. -/
def Represents (P : Measure (Ω × B)) (μ : Measure Ω) (f : B → ℝ) (S : Ω → ℝ) : Prop :=
  ∀ H : Ω → ℝ, Test H 2 →
    (∫ u, H u.1 * f u.2 ∂P) = ∫ ω, H ω * S ω ∂μ

theorem recover [IsProbabilityMeasure π] (γ : Measure G) [IsProbabilityMeasure γ]
    (hy : Measurable y) (hp : P.fst = μ) (hf : Test f 1) (hS : Test S 1)
    (he : Represents P μ f S) {d : ℝ}
    (hk : klDiv P (μ.prod π) ≠ ⊤)
    (hc : (klDiv P (μ.prod π)).toReal ≤
      (klDiv (joint P γ y) (((μ.prod γ).map y).prod π)).toReal + d^4/8) :
    ∃ q : D → ℝ, Test q 1 ∧
      (∫ ω, |S ω - mean γ y q ω|^2 ∂μ) ≤ d^2 := by
  have hu := chain P μ π γ hy
  have hn := ne_top_of_le_ne_top hk hu
  have h₁ := ENNReal.add_ne_top.mp hn
  have hv := ENNReal.toReal_mono hk hu
  rw [ENNReal.toReal_add h₁.1 h₁.2] at hv
  have ht := QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior.pinsker h₁.2
  have hb : 2 * tvDist (total P γ y) (joint P γ y ⊗ₘ reverse μ γ y) ≤ d^2 := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) tvDist_nonneg) (sq_nonneg d)).mp
    nlinarith only [ht, hv, hc]
  let q := estimate P γ y f
  have hq := estimate_test P γ y hf
  refine ⟨q,hq,?_⟩
  let W := mean γ y q
  have hw : Test W 1 := mean_test γ hy hq
  let H : Ω → ℝ := fun ω => S ω - W ω
  have hH : Test H 2 := by
    refine ⟨hS.1.sub hw.1, fun ω => (abs_sub _ _).trans ?_⟩
    linarith only [hS.2 ω, hw.2 ω]
  have hU : Test (fun u : (D × B) × Ω => H u.2 * f u.1.2) (2*1) :=
    (hH.comp measurable_snd).mul (hf.comp measurable_fst.snd)
  have hm := hU.variation (μ := total P γ y) (ν := joint P γ y ⊗ₘ reverse μ γ y)
  rw [total_integral P γ hy hH hf, he H hH, reverse_integral γ hy hp hH hf, mul_one,
    ← integral_sub ((hH.mul hS).integrable μ) ((hH.mul hw).integrable μ)] at hm
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (hm.trans hb))
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change |S ω - W ω|^2 = (S ω - W ω)*S ω - (S ω - W ω)*W ω
  rw [sq_abs]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict
end
