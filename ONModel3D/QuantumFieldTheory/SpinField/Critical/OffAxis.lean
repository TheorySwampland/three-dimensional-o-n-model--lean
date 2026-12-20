module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.FrequencyRatio

/-! The ratio estimate is continuous away from the coordinate planes.
Its multiplicative triangle inequality allows extension from a single
conull set without choosing incompatible versions of the slices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter Set
open scoped Topology

def offAxes : Set FrequencyTorus := {p | ∀ i, p i ≠ 0}

theorem isOpen_offAxes : IsOpen offAxes := by
  rw [offAxes,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const

theorem ae_offAxes : ∀ᵐ p ∂frequencyHaar, p ∈ offAxes := by
  have h : ∀ᵐ t ∂phaseHaar, t ≠ 0 := by simp [ae_iff]
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ => phaseHaar) i).quasiMeasurePreserving.tendsto_ae.eventually h

theorem angleRatio_one {x y : UnitAddCircle} (h : angleNorm y ≤ angleNorm x) :
    angleRatio x y = 1 := by
  by_cases hx : x = 0
  · simp [angleRatio,hx,angleNorm]
  rw [angleRatio,max_eq_left ((div_le_one (angleNorm_pos hx)).mpr h),one_pow]

theorem angleRatio_triangle (x y z : UnitAddCircle) (hy : y ≠ 0) :
    angleRatio x z ≤ angleRatio x y * angleRatio y z := by
  unfold angleRatio
  rw [← mul_pow]
  apply pow_le_pow_left₀ (le_max_of_le_left zero_le_one)
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) ?_
  rw [← div_mul_div_cancel₀ (angleNorm_pos hy).ne',mul_comm]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _)
    (div_nonneg (angleNorm_nonneg _) (angleNorm_nonneg _)) (le_max_of_le_left zero_le_one)

theorem frequencyRatio_pos (p q : FrequencyTorus) : 0 < frequencyRatio p q :=
  zero_lt_one.trans_le (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_left _ _))

theorem frequencyRatio_one {p q : FrequencyTorus} (h : ∀ i, angleNorm (q i) ≤ angleNorm (p i)) :
    frequencyRatio p q = 1 := Finset.prod_eq_one fun i _ => angleRatio_one (h i)

theorem frequencyRatio_self (p : FrequencyTorus) : frequencyRatio p p = 1 :=
  frequencyRatio_one fun _ => le_rfl

theorem frequencyRatio_triangle (p q r : FrequencyTorus) (hq : q ∈ offAxes) :
    frequencyRatio p r ≤ frequencyRatio p q * frequencyRatio q r := by
  unfold frequencyRatio
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => angleRatio_nonneg _ _) fun i _ =>
    angleRatio_triangle _ _ _ (hq i)

theorem continuousAt_frequencyRatio {X : Type} [TopologicalSpace X] {x : X}
    {p q : X → FrequencyTorus} (hp : ContinuousAt p x) (hq : ContinuousAt q x)
    (hx : p x ∈ offAxes) : ContinuousAt (fun y => frequencyRatio (p y) (q y)) x := by
  unfold ContinuousAt frequencyRatio
  refine tendsto_finsetProd _ fun i _ => ?_
  have hc : Continuous (fun z : FrequencyTorus => angleNorm (z i)) :=
    continuous_angleNorm.comp (continuous_apply i)
  exact (continuousAt_const.sup ((hc.continuousAt.comp hq).div
    (hc.continuousAt.comp hp) (angleNorm_pos (hx i)).ne')).pow 2

/-- A strict failure at a continuity point would persist on a set of
positive measure. The extra predicate can restrict the comparison to
the region where two angles are strictly ordered. -/
theorem le_of_ae_at {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {x : X} {f g : X → ℝ} {P : X → Prop}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hp : ∀ᶠ y in 𝓝 x, P y)
    (he : ∀ᵐ y ∂μ, P y → f y ≤ g y) : f x ≤ g x := by
  by_contra! h
  have ht : ∀ᶠ y in 𝓝 x, ¬(P y → f y ≤ g y) := by
    filter_upwards [hp,hg.eventually_lt hf h] with y hy hlt
    exact fun hle => hlt.not_ge (hle hy)
  exact (μ.measure_pos_of_mem_nhds ht).ne' (ae_iff.mp he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
