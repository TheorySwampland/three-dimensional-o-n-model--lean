module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Mean

/-! A continuous version of a conditional mean has almost surely the conditional
slope as its derivative along the orbits,
continuity/scalar-variance/physical.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open MeasureTheory ProbabilityTheory
open Orbit

variable {Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {T : Turn Ω} {U J D D₁ P : Ω → ℝ}

omit [StandardBorelSpace Ω] in
/-- The turns preserve the null sets. -/
theorem IsSteady.ae_move (h : IsSteady ν T U) (hU : Continuous U) {A : Set Ω} (hA : MeasurableSet A)
    (h0 : ν A = 0) (t : ℝ) : ∀ᵐ ω ∂ν, T.move t ω ∉ A := by
  let F : Ω → ℝ := A.indicator fun _ => 1
  have hF : Measurable F := measurable_const.indicator hA
  have hb (ω : Ω) : 0 ≤ F ω ∧ F ω ≤ 1 := by
    by_cases hω : ω ∈ A <;> simp [F, hω]
  have h1 := h t F hF ⟨1, fun ω => by rw [abs_of_nonneg (hb ω).1]; exact (hb ω).2⟩
  have h2 : ∫ ω, F ω ∂ν = 0 := by
    rw [integral_indicator_const _ hA, measureReal_def, h0]
    simp
  rw [h2] at h1
  have hw : Continuous fun ω => Real.exp (U (T.move t ω) - U ω) :=
    ((hU.comp (T.continuous_right t)).sub hU).rexp
  obtain ⟨c, -, hc⟩ := exists_bound hw
  have hi : Integrable (fun ω => F (T.move t ω) * Real.exp (U (T.move t ω) - U ω)) ν := by
    refine integrable_bounded (c := c) ((hF.comp (T.continuous_right t).measurable).mul
      hw.measurable) fun ω => ?_
    rw [abs_mul, abs_of_nonneg (hb _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb _).2).trans (hc ω)
  have h3 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_nonneg (hb _).1 (Real.exp_nonneg _)) hi).mp h1
  filter_upwards [h3] with ω hω hn
  have h4 : F (T.move t ω) = 1 := by simp [F, hn]
  simp only [Pi.zero_apply, h4, one_mul] at hω
  exact (Real.exp_pos _).ne' hω

/-- The derivative of a continuous version of the conditional mean. -/
theorem ae_hasDerivAt (hm : m ≤ mΩ) (hT : ∀ t, Measurable[m, m] (T.move t)) (hs : IsSteady ν T U)
    (hU : T.HasSlope U J) (hD : T.HasSlope D D₁) (hP : Continuous P) (he : P =ᵐ[ν] cond m ν D) :
    ∀ᵐ ω ∂ν, HasDerivAt (fun t => P (T.move t ω)) (condSlope m ν J D D₁ ω) 0 := by
  have hA : MeasurableSet {ω | P ω ≠ cond m ν D ω} :=
    (measurableSet_eq_fun hP.measurable ((measurable_cond hD.base).mono hm le_rfl)).compl
  have h1 (t : ℝ) : ∀ᵐ ω ∂ν, ctilt m ν T U D t ω =
      P (T.move t ω) * ctilt m ν T U (fun _ => 1) t ω := by
    filter_upwards [hs.transport hm hT hU.base hD.base t, hs.ae_move hU.base hA he t] with ω e1 e2
    rw [e1, not_not.mp e2]
  have h2 : ∀ᵐ ω ∂ν, ∀ q : ℚ, ctilt m ν T U D q ω =
      P (T.move q ω) * ctilt m ν T U (fun _ => 1) q ω := ae_all_iff.mpr fun q => h1 q
  filter_upwards [h2] with ω hω
  have c1 : Continuous fun t => ctilt m ν T U D t ω := Turn.continuous_tilt hD hU
  have c2 : Continuous fun t => ctilt m ν T U (fun _ => 1) t ω :=
    Turn.continuous_tilt (T.hasSlope_const 1) hU
  have c3 : Continuous fun t => P (T.move t ω) :=
    hP.comp (T.continuous_move.comp (continuous_id.prodMk continuous_const))
  have h3 : (fun t => ctilt m ν T U D t ω) =
      fun t => P (T.move t ω) * ctilt m ν T U (fun _ => 1) t ω :=
    Continuous.ext_on Rat.isDenseEmbedding_coe_real.dense c1 (c3.mul c2) (by
      rintro _ ⟨q, rfl⟩
      exact hω q)
  have hpos (t : ℝ) : 0 < ctilt m ν T U (fun _ => 1) t ω := Turn.tilt_pos hU.base t
  have d1 := Turn.hasDerivAt_tilt (μ := condExpKernel ν m ω) hD hU 0
  have d2 := Turn.hasDerivAt_tilt (μ := condExpKernel ν m ω) (T.hasSlope_const 1) hU 0
  have h4 : (fun t => P (T.move t ω)) = fun t => T.tilt U (condExpKernel ν m ω) D t /
      T.tilt U (condExpKernel ν m ω) (fun _ => 1) t := by
    funext t
    refine (eq_div_iff (hpos t).ne').mpr ?_
    exact (congrFun h3 t).symm
  rw [h4]
  refine (d1.div d2 (hpos 0).ne').congr_deriv ?_
  simp only [Turn.tilt_zero, integral_const, probReal_univ, one_smul, one_pow, div_one, mul_one,
    zero_add, one_mul]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
