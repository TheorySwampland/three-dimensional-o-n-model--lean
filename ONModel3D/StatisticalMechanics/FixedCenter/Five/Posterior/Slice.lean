module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Box
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle

/-! Integration by parts in a rectangular box for `centerstep/heat.md` (4).
The derivative is only taken in one coordinate. The functions used here vanish
at both ends of that coordinate, so the formula needs no surface measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Function Set
open scoped unitInterval

variable {ι : Type} [DecidableEq ι] {d x : ι → ℝ} {i : ι}

private theorem box_update_mem (hx : x ∈ Icc 0 d) {t : ℝ} (ht : t ∈ Icc 0 (d i)) :
    update x i t ∈ Icc 0 d := by
  rw [← pi_univ_Icc] at hx ⊢
  intro j hj
  by_cases h : j = i
  · subst j
    simpa only [update_self, Pi.zero_apply] using ht
  · rw [update_of_ne h]
    exact hx j hj

private theorem integral_coordinate (hx : x ∈ Icc 0 d) (hi : 0 < d i)
    {f g : (ι → ℝ) → ℝ} (hf : ContinuousOn f (Icc 0 d)) (hg : ContinuousOn g (Icc 0 d))
    (h : ∀ x ∈ Icc 0 d, HasDerivWithinAt (fun t => f (update x i t)) (g x) (Icc 0 (d i)) (x i))
    (h0 : ∀ x, x i = 0 → f x = 0) (h1 : ∀ x, x i = d i → f x = 0) :
    (∫ s : I, g (update x i (d i * s.val))) = 0 := by
  have hu : ContinuousOn (update x i) (Icc 0 (d i)) :=
    ((continuous_const (y := x)).update i continuous_id).continuousOn
  have hm : MapsTo (update x i) (Icc 0 (d i)) (Icc 0 d) := fun _ ht => box_update_mem hx ht
  have he (s : ℝ) (hs : s ∈ Ioo 0 (d i)) :
      HasDerivAt (fun r => f (update x i r)) (g (update x i s)) s := by
    have he := h _ (hm (Ioo_subset_Icc_self hs))
    simp only [update_idem, update_self] at he
    exact he.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hi.le
    (hf.comp hu hm) he ((hg.comp hu hm).intervalIntegrable_of_Icc hi.le)
  have hz : (∫ s in (0:ℝ)..d i, g (update x i s)) = 0 := by
    rw [hv, comp_apply, comp_apply, h0 _ (update_self _ _ _), h1 _ (update_self _ _ _), sub_self]
  rw [unitInterval.measurePreserving_subtypeVal.integral_comp
    unitInterval.measurableEmbedding_subtypeVal (fun s => g (update x i (d i * s)))]
  change (∫ s in Icc (0 : ℝ) 1, g (update x i (d i * s))) = 0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun s => g (update x i s)) hi.ne',
    mul_zero, mul_one, hz, smul_zero]

variable [Fintype ι]

/-- A continuous coordinate derivative integrates to zero if its primitive vanishes
on both opposite faces. -/
theorem integral_box_derivative (hd : ∀ j, 0 < d j) (i : ι)
    {f g : (ι → ℝ) → ℝ} (hf : ContinuousOn f (Icc 0 d)) (hg : ContinuousOn g (Icc 0 d))
    (h : ∀ x ∈ Icc 0 d, HasDerivWithinAt (fun t => f (update x i t)) (g x) (Icc 0 (d i)) (x i))
    (h0 : ∀ x, x i = 0 → f x = 0) (h1 : ∀ x, x i = d i → f x = 0) :
    (∫ x in Icc 0 d, g x) = 0 := by
  let T (q : ι → I) (j : ι) := d j * (q j).val
  have hT : Continuous T := continuous_pi fun j =>
    (continuous_subtypeVal.comp (continuous_apply j)).const_mul (d j)
  have hm (q : ι → I) : T q ∈ Icc 0 d :=
    ⟨fun j => mul_nonneg (hd j).le (q j).property.1,
      fun j => mul_le_of_le_one_right (hd j).le (q j).property.2⟩
  have he (q : ι → I) (s : I) : T (update q i s) = update (T q) i (d i * s.val) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [T]
    · simp [T, hj]
  have hc : Continuous (g ∘ T) := hg.comp_continuous hT hm
  have hi := hc.integrable_of_hasCompactSupport (μ := Measure.pi fun _ => (volume : Measure I))
    (.of_compactSpace _)
  rw [integral_box_of_continuousOn hd hg, volume_pi]
  change (∏ i, d i) * (∫ q, (g ∘ T) q ∂Measure.pi fun _ => (volume : Measure I)) = 0
  rw [Stiffness.Mark.integral_resample _ i hi]
  simp only [comp_apply, he, integral_coordinate (hm _) (hd i) hf hg h h0 h1, integral_zero, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
