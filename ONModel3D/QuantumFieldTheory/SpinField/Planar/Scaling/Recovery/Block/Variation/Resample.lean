module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Project

/-! Averaging a bounded test on the first record is dual to averaging
the density. The second observation is left unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Joint)

variable {Ω I : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype I] [mI : MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure Ω} [IsFiniteMeasure μ] {u : Ω → I} {K F : Ω × Ω → ℝ} {C : ℝ}

omit [Fintype I] [mI : MeasurableSpace I] [MeasurableSingletonClass I] in
theorem abs_project (μ : Measure Ω) [IsFiniteMeasure μ] (u : Ω → I)
    (hv : ∀ p, |F p| ≤ C) (q : Ω × Ω) : |project μ u F q| ≤ C := by
  let S := cell u (u q.1)
  have hC := (abs_nonneg _).trans (hv q)
  by_cases hz : μ.real S = 0
  · change |(∫ x in S, F (x,q.2) ∂μ) / μ.real S| ≤ C
    rw [hz,div_zero,abs_zero]
    exact hC
  have hp : 0 < μ.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  change |(∫ x in S, F (x,q.2) ∂μ) / μ.real S| ≤ C
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm,← smul_eq_mul,← setIntegral_const]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (integrable_const _) (.of_forall fun x => hv (x,q.2)))

omit [IsFiniteMeasure μ] in
theorem average_swap {f g : Ω → ℝ} (hu : Measurable u)
    (hl : Integrable (fun x => f x * average μ u g x) μ)
    (hr : Integrable (fun x => average μ u f x * g x) μ) :
    (∫ x, f x * average μ u g x ∂μ) = ∫ x, average μ u f x * g x ∂μ := by
  rw [cells hu hl,cells hu hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (k : Ω → ℝ) (x : Ω) (hx : x ∈ cell u i) :
      average μ u k x = (∫ y in cell u i, k y ∂μ) / μ.real (cell u i) := by
    rw [average,show u x = i from hx]
  rw [setIntegral_congr_fun (measurable_cell hu i)
      (show Set.EqOn (fun x => f x * average μ u g x)
        (fun x => f x * ((∫ y in cell u i, g y ∂μ) / μ.real (cell u i))) (cell u i)
        from fun x hx => congrArg (f x * ·) (he g x hx)),
    setIntegral_congr_fun (measurable_cell hu i)
      (show Set.EqOn (fun x => average μ u f x * g x)
        (fun x => ((∫ y in cell u i, f y ∂μ) / μ.real (cell u i)) * g x) (cell u i)
        from fun x hx => congrArg (· * g x) (he f x hx)),
    integral_mul_const,integral_const_mul,div_mul_eq_mul_div,mul_div_assoc]

theorem measurable_project (μ : Measure Ω) [IsFiniteMeasure μ]
    (ha : mA ≤ m) (hf : Measurable[mA.prod mB] F) :
    Measurable[(MeasurableSpace.comap u inferInstance).prod mB] (project μ u F) := by
  let G (q : I × Ω) := (∫ x in cell u q.1, F (x,q.2) ∂μ) / μ.real (cell u q.1)
  have hh : Measurable[m.prod mB] F :=
    hf.mono (MeasurableSpace.prod_mono ha le_rfl) le_rfl
  have hg : Measurable[mI.prod mB] G := by
    refine measurable_from_prod_countable_right fun i => ?_
    have ht : Measurable[mB] (fun y => ∫ x in cell u i, F (x,y) ∂μ) :=
      (@StronglyMeasurable.integral_prod_left' Ω Ω ℝ m mB
        (μ.restrict (cell u i)) _ _ _ F hh.stronglyMeasurable).measurable
    exact ht.div_const (μ.real (cell u i))
  have h₁ : Measurable[(MeasurableSpace.comap u inferInstance).prod mB] (fun q => u q.1) :=
    (comap_measurable u).comp measurable_fst
  exact hg.comp (h₁.prodMk measurable_snd)

theorem integral_project_swap (hu : Measurable u) (hk : Integrable K (μ.prod μ))
    (hf : Measurable F) (hv : ∀ q, |F q| ≤ C) :
    (∫ q, K q * project μ u F q ∂μ.prod μ) =
      ∫ q, project μ u K q * F q ∂μ.prod μ := by
  have hi : Integrable F (μ.prod μ) := Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun q => (Real.norm_eq_abs _).trans_le (hv q))
  have hl := hk.mul_bdd (integrable_project hu hi).aestronglyMeasurable
    (.of_forall fun q => (Real.norm_eq_abs _).trans_le (abs_project μ u hv q))
  have hr := (integrable_project hu hk).mul_bdd hi.aestronglyMeasurable
    (.of_forall fun q => (Real.norm_eq_abs _).trans_le (hv q))
  rw [integral_prod_symm _ hl,integral_prod_symm _ hr]
  refine integral_congr_ae ?_
  filter_upwards [hl.prod_left_ae,hr.prod_left_ae] with y hy hy'
  exact average_swap (f := fun x => K (x,y)) (g := fun x => F (x,y)) hu hy hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
