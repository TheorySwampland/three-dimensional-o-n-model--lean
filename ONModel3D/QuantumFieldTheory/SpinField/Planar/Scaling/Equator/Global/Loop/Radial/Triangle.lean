module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Reflection
import Mathlib.Tactic.Ring

/-! Integrate the projected pressures over the position of the cut.
Each arc point contributes on a triangle whose angle integral is
the missing cosine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Real MeasureTheory Set

variable {p : ℝ → ℝ} {L a r c σ : ℝ}

private def sweep (p : ℝ → ℝ) (a θ : ℝ) :=
  (Ioc 0 a).indicator (fun x => sin (a-x) * p x) θ

private theorem sweep_integrable (hp : IntegrableOn p (Icc 0 L)) :
    Integrable (Function.uncurry (sweep p))
      ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L))) := by
  let μ := volume.restrict (Ioc (0:ℝ) L)
  have hi : Integrable p μ := hp.mono_set Ioc_subset_Icc_self
  have hm : AEStronglyMeasurable (Function.uncurry (sweep p)) (μ.prod μ) := by
    have hd : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioc 0 q.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    exact (((measurable_sin.comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      (hi.comp_snd μ).aestronglyMeasurable).indicator hd)
  refine ((hi.comp_snd μ).norm).mono' hm ?_
  filter_upwards with x
  simp only [Function.uncurry,sweep]
  by_cases hx : x.2 ∈ Ioc 0 x.1
  · rw [indicator_of_mem hx,norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
  rw [indicator_of_notMem hx,norm_zero]
  exact norm_nonneg _

private theorem slice (ha : a ∈ Ioc 0 L) :
    (∫ θ in Ioc (0:ℝ) L, sweep p a θ) = bend p a := by
  unfold sweep
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc_right ha.2),bend, intervalIntegral.integral_of_le ha.1.le]

private theorem column (hx : a ∈ Ioc 0 L) :
    (∫ t in Ioc (0:ℝ) L, sweep p t a) = (1 - cos (L-a)) * p a := by
  have he (t : ℝ) : sweep p t a =
      (Ici a).indicator (fun t => sin (t-a) * p a) t := by
    simp [sweep,indicator, hx.1]
  have hj : Ioc 0 L ∩ Ici a = Icc a L := by
    ext t
    simp only [mem_inter_iff,mem_Ioc,mem_Icc,mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hx.1.trans_le h.1,h.2⟩,h.1⟩⟩
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ici,hj,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx.2,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_right sin,sub_self,integral_sin,cos_zero]

theorem bend_integrable (hl : 0 ≤ L) (hp : IntegrableOn p (Icc 0 L)) :
    IntervalIntegrable (bend p) volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
  refine (sweep_integrable hp).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact slice hx

theorem bend_integral (hl : 0 ≤ L) (hp : IntegrableOn p (Icc 0 L))
    (hm : ∀ x ∈ Icc 0 L, p (L-x) = p x) :
    (∫ a in (0:ℝ)..L, bend p a) = ∫ θ in (0:ℝ)..L, (1 - cos θ) * p θ := by
  have he : (∫ θ in (0:ℝ)..L, (1 - cos (L-θ)) * p θ) =
      ∫ θ in (0:ℝ)..L, (1 - cos θ) * p θ := by
    have hj := intervalIntegral.integral_comp_sub_left (a := 0) (b := L)
      (fun θ => (1 - cos θ) * p θ) L
    rw [sub_zero,sub_self] at hj
    rw [← hj]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    exact fun x hx => congrArg (fun z => (1 - cos (L-x)) * z) (hm x hx).symm
  rw [← he,intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc (fun _ h => (slice h).symm)) ?_
  rw [integral_integral_swap (sweep_integrable hp)]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ h => column h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
end
