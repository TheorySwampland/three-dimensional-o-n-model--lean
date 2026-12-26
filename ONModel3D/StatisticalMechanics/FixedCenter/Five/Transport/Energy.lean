module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Curvature
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Pair

/-! Integrated Hessian bound in velocity.md (1). All measurability for the time
integral comes from the explicit expression in terms of the endpoint derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open Matrix MeasureTheory Set Linear

variable {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ → ℝ} {K : Set (ι → ℝ)}
  {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "P" => ((ι → ℝ) × (ι → ℝ))

theorem Regular.curvature_bound (hr : Regular K c π) (hc : Smooth c)
    (hbound : ∀ x, deriv (deriv c) x ≤ 1) :
    ∀ᵐ z ∂π, IntegrableOn (curvature c π z) (Ioc 0 1) ∧
      (∫ s in Ioc (0 : ℝ) 1, curvature c π z s) ≤ Differential.debit c π z := by
  filter_upwards [hr.ae] with z hz
  have ha : ∀ i, 0 < weight c z i := fun _ => hc.pos _
  have hi := intervalIntegrable_hsSq_hessian ha hz.2.2.2.2.2
  have h := integral_hsSq_hessian_le ha hz.2.2.2.2.2 (fun _ => hbound _)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi, h⟩

theorem Regular.integrable_curvature (hr : Regular K c π) (hc : Smooth c)
    (hbound : ∀ x, deriv (deriv c) x ≤ 1) (hdebit : Integrable (Differential.debit c π) π) :
    Integrable (Function.uncurry (curvature c π)) (π.prod (volume.restrict (Ioc 0 1))) := by
  have h := hr.curvature_bound hc hbound
  have hm := (measurable_curvature hc π).aestronglyMeasurable
    (μ := π.prod (volume.restrict (Ioc 0 1)))
  refine (integrable_prod_iff hm).mpr ⟨h.mono fun _ hz => hz.1, ?_⟩
  refine hdebit.mono' hm.norm.integral_prod_right' ?_
  filter_upwards [h] with z hz
  change ‖∫ s in Ioc (0 : ℝ) 1, ‖curvature c π z s‖‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [Real.norm_of_nonneg (curvature_nonneg c π z _)]
  exact hz.2

theorem Regular.energy_le [IsFiniteMeasure π] (hr : Regular K c π) (hc : Smooth c)
    (hbound : ∀ x, deriv (deriv c) x ≤ 1) (hdebit : Integrable (Differential.debit c π) π) :
    IntervalIntegrable (energy c π) volume 0 1 ∧
    (∫ s in (0 : ℝ)..1, energy c π s) ≤ ∫ z, Differential.debit c π z ∂π := by
  have hi := hr.integrable_curvature hc hbound hdebit
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine ⟨hi.integral_prod_right, ?_⟩
  unfold energy
  rw [← integral_integral_swap (f := curvature c π) hi]
  exact integral_mono_ae hi.integral_prod_left hdebit
    ((hr.curvature_bound hc hbound).mono fun _ hz => hz.2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
