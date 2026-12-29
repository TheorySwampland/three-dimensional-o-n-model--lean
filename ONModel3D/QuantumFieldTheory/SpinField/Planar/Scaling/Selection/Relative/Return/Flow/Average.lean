module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Release
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Parametric

/-! A previous report supplies both the prior and an arbitrary
bounded weight. The estimate uses one common precision at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open Filter MeasureTheory StatisticalMechanics.FixedCenter.Five
open Stress.Fixed.Construction.Posterior.Precision
open scoped Topology

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {S : K → Ω → ℝ} {X Y Z : Ω → ℝ}

variable {E : Type} [MeasurableSpace E] {μ : E → ProbabilityMeasure Ω} {A : E → K → Ω → ℝ}
    {F G : E → Ω → ℝ} {W : E → ℝ} {B C D H M : ℝ}

theorem measurable_weighted
    (hμ : Measurable fun p => (μ p).toMeasure)
    (ha : ∀ p i, Continuous (A p i)) (hf : ∀ p, Continuous (F p))
    (hg : ∀ p, Continuous (G p))
    (hma : ∀ i, Measurable fun z : E × Ω => A z.1 i z.2)
    (hmf : Measurable (Function.uncurry F)) (hmg : Measurable (Function.uncurry G))
    (hw : Measurable W) (i : K) :
    Measurable fun z : E × ℝ =>
      W z.1 * response (μ z.1) (scale (A z.1) z.2) (F z.1) (G z.1) (A z.1 i) := by
  have hc {X : E → Ω → ℝ} (hx : Measurable (Function.uncurry X)) :
      Measurable fun z : E × ℝ =>
        cross (μ z.1) (scale (A z.1) z.2) (X z.1) (A z.1 i) :=
    measurable_cross_family (E := E × ℝ) (fun z => μ z.1) (hμ.comp measurable_fst)
      (S := fun z => scale (A z.1) z.2) (X := fun z => X z.1) (Y := fun z => A z.1 i)
      (fun j => measurable_fst.snd.sqrt.mul
        ((hma j).comp (measurable_fst.fst.prodMk measurable_snd)))
      (hx.comp (measurable_fst.fst.prodMk measurable_snd))
      ((hma i).comp (measurable_fst.fst.prodMk measurable_snd))
  simp_rw [fun p t => split_cross (μ p) (signal_continuous (ha p) t) (hf p) (hg p) (ha p i)]
  exact (hw.comp measurable_fst).mul
    ((((hc (X := fun p => F p + G p) (hmf.add hmg)).sub (hc hmf)).sub (hc hmg)).div_const 2)

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem response_bound (ν : ProbabilityMeasure Ω) (hs : ∀ i, Measurable (S i))
    (hx : ∀ x, |X x| ≤ B) (hy : ∀ x, |Y x| ≤ C) (hz : ∀ x, |Z x| ≤ D) :
    |response ν S X Y Z| ≤ 2 * (B*D) * (2 * (C*D)) := by
  unfold response
  apply abs_mean
  intro p
  have hp := post_probability ν hs (report S p)
  rw [abs_mul]
  have hu := abs_covariance (post ν S (report S p)) hx hz
  have hv := abs_covariance (post ν S (report S p)) hy hz
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

theorem average (ρ : Measure E) [IsFiniteMeasure ρ]
    (hμ : Measurable fun p => (μ p).toMeasure)
    (ha : ∀ p i, Continuous (A p i)) (hf : ∀ p, Continuous (F p))
    (hg : ∀ p, Continuous (G p))
    (hma : ∀ i, Measurable fun z : E × Ω => A z.1 i z.2)
    (hmf : Measurable (Function.uncurry F)) (hmg : Measurable (Function.uncurry G))
    (hw : Measurable W) (hb : ∀ p, |W p| ≤ M)
    (hA : ∀ p i x, |A p i x| ≤ D) (hF : ∀ p x, |F p x| ≤ B) (hG : ∀ p x, |G p x| ≤ C)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i, ∫ p, |W p *
      response (μ p) (scale (A p) t) (F p) (G p) (A p i)| ∂ρ) ≤ H) :
    (∫ p, |W p * (covariance (μ p).toMeasure (F p) (G p) -
      remainder (μ p) (A p) (F p) (G p))| ∂ρ) ≤ H := by
  let π := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hp : IsProbabilityMeasure π := ⟨by simp [π,Real.volume_Ioc]⟩
  let f (i : K) (z : E × ℝ) := W z.1 *
    response (μ z.1) (scale (A z.1) z.2) (F z.1) (G z.1) (A z.1 i)
  have hm (i) : Measurable (f i) := measurable_weighted hμ ha hf hg hma hmf hmg hw i
  have hn (i z) : ‖f i z‖ ≤ M * (2 * (B*D) * (2 * (C*D))) := by
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_mul]
    exact mul_le_mul (hb z.1) (response_bound (μ z.1)
      (fun j => (signal_continuous (ha z.1) z.2 j).measurable)
      (hF z.1) (hG z.1) (hA z.1 i)) (abs_nonneg _) ((abs_nonneg _).trans (hb z.1))
  let g (z : E × ℝ) := ∑ i, f i z
  have hi : Integrable g (ρ.prod π) :=
    integrable_finsetSum _ (fun i _ =>
      Integrable.of_bound (hm i).aestronglyMeasurable _ (.of_forall (hn i)))
  have he (p : E) : W p * (covariance (μ p).toMeasure (F p) (G p) -
      remainder (μ p) (A p) (F p) (G p)) = ∫ t, g (p,t) ∂π := by
    rw [release _ (ha p) (hf p) (hg p),intervalIntegral.integral_of_le zero_le_one,
      ← integral_const_mul]
    simp only [π,g,f,Finset.mul_sum]
  simp_rw [he]
  refine (integral_mono hi.integral_prod_left.abs hi.abs.integral_prod_left
    (fun _ => abs_integral_le_integral_abs)).trans ?_
  rw [← integral_prod _ hi.abs,integral_prod_symm _ hi.abs]
  refine (integral_mono_ae hi.abs.integral_prod_right (integrable_const H) ?_).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])
  filter_upwards [show ∀ᵐ t ∂π, t ∈ Set.Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
    with t ht
  have hif (i) : Integrable (fun p => |f i (p,t)|) ρ :=
    (Integrable.of_bound ((hm i).comp measurable_prodMk_right).aestronglyMeasurable _
      (.of_forall fun p => hn i (p,t))).abs
  refine le_trans ?_ (h t (Set.Ioc_subset_Icc_self ht))
  change _ ≤ ∑ i, ∫ p, |f i (p,t)| ∂ρ
  rw [← integral_finsetSum _ (fun i _ => hif i)]
  refine integral_mono (integrable_finsetSum _ (fun i _ =>
    Integrable.of_bound ((hm i).comp measurable_prodMk_right).aestronglyMeasurable _
      (.of_forall fun p => hn i (p,t)))).abs (integrable_finsetSum _ (fun i _ => hif i)) ?_
  exact fun p => Finset.abs_sum_le_sum_abs _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
