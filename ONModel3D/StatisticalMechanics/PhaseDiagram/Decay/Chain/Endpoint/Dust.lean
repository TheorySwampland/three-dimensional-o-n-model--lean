module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Cell

/-! The random marks: the point `c + s ξ` with a fixed radial law of `ξ` in the shell
`1 ≤ ‖ξ‖ ≤ 2`, whose density is Lipschitz. A shift by `d` changes the law by a multiple of
`‖d‖ / s`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {c d : Space} {s : ℝ} {F : Space → ℝ} {M : ℝ}

/-- A tent in the radial direction. -/
def tent (ξ : Space) : ℝ := max 0 (1 - 4 * |‖ξ‖ - 3 / 2|)

theorem continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

theorem tent_nonneg (ξ : Space) : 0 ≤ tent ξ := le_max_left _ _

theorem tent_shell {ξ : Space} (h : tent ξ ≠ 0) : 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 := by
  have h1 : |‖ξ‖ - 3 / 2| < 1 / 4 := by
    by_contra! h2
    exact h (max_eq_left (by linarith))
  obtain ⟨h2,h3⟩ := abs_lt.mp h1
  constructor <;> linarith

theorem tent_sub (ξ η : Space) : |tent ξ - tent η| ≤ 4 * ‖ξ - η‖ := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),
    show 1 - 4 * |‖ξ‖ - 3 / 2| - (1 - 4 * |‖η‖ - 3 / 2|) = 4 * (|‖η‖ - 3 / 2| - |‖ξ‖ - 3 / 2|) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans ?_) (by norm_num)
  rw [sub_sub_sub_cancel_right,norm_sub_rev]
  exact abs_norm_sub_norm_le η ξ

theorem compact_tent : HasCompactSupport tent :=
  .of_support_subset_isCompact (isCompact_closedBall 0 2) fun _ hξ =>
    mem_closedBall_zero_iff.mpr (tent_shell hξ).2

theorem integrable_tent : Integrable tent :=
  continuous_tent.integrable_of_hasCompactSupport compact_tent

theorem tent_mass : 0 < ∫ ξ, tent ξ := by
  refine continuous_tent.integral_pos_of_hasCompactSupport_nonneg_ne_zero compact_tent tent_nonneg
    (x := EuclideanSpace.single 0 (3 / 2)) ?_
  rw [tent,PiLp.norm_single,Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- The normalized density of `ξ`. -/
def grain (ξ : Space) : ℝ := tent ξ / ∫ ξ, tent ξ

theorem grain_nonneg (ξ : Space) : 0 ≤ grain ξ := div_nonneg (tent_nonneg ξ) tent_mass.le

theorem continuous_grain : Continuous grain := continuous_tent.div_const _

theorem grain_shell {ξ : Space} (h : grain ξ ≠ 0) : 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 :=
  tent_shell fun h1 => h (by rw [grain,h1,zero_div])

theorem integrable_grain : Integrable grain := integrable_tent.div_const _

theorem integral_grain : ∫ ξ, grain ξ = 1 := by
  simp only [grain]
  rw [integral_div,div_self tent_mass.ne']

theorem grain_neg (ξ : Space) : grain (-ξ) = grain ξ := by simp only [grain,tent,norm_neg]

theorem grain_shift : ∃ K : ℝ, 0 < K ∧ ∀ d : Space, ∫ ξ, |grain (ξ - d) - grain ξ| ≤ K * ‖d‖ := by
  let m := ∫ ξ, tent ξ
  have hm : 0 < m := tent_mass
  let V := volume.real (closedBall (0:Space) 3)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨4 / m * V + 2,by positivity,fun d => ?_⟩
  have hi : Integrable fun ξ => grain (ξ - d) := integrable_grain.comp_sub_right d
  rcases le_or_gt ‖d‖ 1 with hd | hd
  · have h0 (ξ : Space) (hξ : ξ ∉ closedBall (0:Space) 3) : |grain (ξ - d) - grain ξ| = 0 := by
      rw [mem_closedBall_zero_iff,not_le] at hξ
      have h1 : grain ξ = 0 := by_contra fun h => by linarith [(grain_shell h).2]
      have h2 : grain (ξ - d) = 0 := by_contra fun h => by
        linarith [(grain_shell h).2,norm_le_norm_sub_add ξ d]
      rw [h1,h2,sub_zero,abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall (0:Space) 3)
      (f := fun ξ => |grain (ξ - d) - grain ξ|) (C := 4 / m * ‖d‖) measure_closedBall_lt_top
      fun ξ _ => by
        rw [Real.norm_eq_abs,abs_abs,grain,grain,← sub_div,abs_div,abs_of_pos hm]
        refine (div_le_div_of_nonneg_right (tent_sub _ _) hm.le).trans_eq ?_
        rw [sub_sub_cancel_left,norm_neg]
        ring
    refine (le_abs_self _).trans (h1.trans ?_)
    change 4 / m * ‖d‖ * V ≤ _
    nlinarith [norm_nonneg d]
  · calc ∫ ξ, |grain (ξ - d) - grain ξ| ≤ ∫ ξ, (grain (ξ - d) + grain ξ) := by
          refine integral_mono (hi.sub integrable_grain).abs (hi.add integrable_grain) fun ξ => ?_
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_of_nonneg (grain_nonneg _),abs_of_nonneg (grain_nonneg _)]
      _ = 2 := by
          rw [integral_add hi integrable_grain,integral_sub_right_eq_self grain d,integral_grain]
          norm_num
      _ ≤ _ := by
          have : 0 ≤ 4 / m * V := by positivity
          nlinarith

/-- The law of the mark `c + s ξ`. -/
def dust (c : Space) (s : ℝ) : Measure Space :=
  (volume.withDensity fun ξ => ENNReal.ofReal (grain ξ)).map fun ξ => c + s • ξ

theorem dust_embedding (c : Space) (hs : s ≠ 0) : MeasurableEmbedding fun ξ : Space => c + s • ξ :=
  ((Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addLeft c)).measurableEmbedding

theorem dust_integral (c : Space) (hs : s ≠ 0) (F : Space → ℝ) :
    ∫ y, F y ∂dust c s = ∫ ξ, grain ξ * F (c + s • ξ) := by
  rw [dust,(dust_embedding c hs).integral_map,integral_withDensity_eq_integral_toReal_smul
    continuous_grain.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun ξ => by
    simp only [ENNReal.toReal_ofReal (grain_nonneg ξ),smul_eq_mul])

instance (c : Space) (s : ℝ) : IsProbabilityMeasure (dust c s) := by
  have h : IsProbabilityMeasure (volume.withDensity fun ξ => ENNReal.ofReal (grain ξ)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_grain (.of_forall grain_nonneg),integral_grain,
      ENNReal.ofReal_one]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr h

theorem dust_volume (c : Space) (hs : s ≠ 0) : dust c s ≪ volume := by
  refine (Measure.AbsolutelyContinuous.map (withDensity_absolutelyContinuous _ _)
    (dust_embedding c hs).measurable).trans ?_
  have h1 : (fun ξ : Space => c + s • ξ) = (fun y => c + y) ∘ fun ξ => s • ξ := rfl
  rw [h1,← Measure.map_map (measurable_const_add c) (measurable_const_smul s),
    Measure.map_addHaar_smul _ hs]
  refine (Measure.AbsolutelyContinuous.map (Measure.smul_absolutelyContinuous)
    (measurable_const_add c)).trans ?_
  rw [map_add_left_eq_self]

theorem dust_shell (c : Space) (hs : 0 < s) : ∀ᵐ y ∂dust c s, s ≤ ‖y - c‖ ∧ ‖y - c‖ ≤ 2 * s := by
  rw [dust,(dust_embedding c hs.ne').ae_map_iff,ae_withDensity_iff
    continuous_grain.measurable.ennreal_ofReal]
  refine .of_forall fun ξ hξ => ?_
  have h1 := grain_shell fun h => hξ (by rw [h,ENNReal.ofReal_zero])
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
  constructor <;> nlinarith

theorem dust_neg (hs : s ≠ 0) (F : Space → ℝ) : ∫ y, F (-y) ∂dust 0 s = ∫ y, F y ∂dust 0 s := by
  rw [dust_integral 0 hs,dust_integral 0 hs,← integral_neg_eq_self]
  simp only [grain_neg,zero_add,smul_neg,neg_neg]

/-- The density of the mark. -/
theorem dust_density (c : Space) (hs : 0 < s) (F : Space → ℝ) :
    ∫ y, F y ∂dust c s = ∫ y, (s⁻¹ ^ 3 * grain (s⁻¹ • (y - c))) * F y := by
  have h1 := Measure.integral_comp_smul (volume : Measure Space)
    (fun y => (s⁻¹ ^ 3 * grain (s⁻¹ • y)) * F (c + y)) s
  rw [finrank_euclideanSpace_fin,abs_of_pos (by positivity),smul_eq_mul] at h1
  have h2 := integral_sub_right_eq_self (μ := volume)
    (fun y => (s⁻¹ ^ 3 * grain (s⁻¹ • y)) * F (c + y)) c
  simp only [add_sub_cancel] at h2
  rw [dust_integral c hs.ne',h2]
  have h3 : ∫ y, (s⁻¹ ^ 3 * grain (s⁻¹ • y)) * F (c + y) = s ^ 3 *
      ∫ ξ, (s⁻¹ ^ 3 * grain (s⁻¹ • (s • ξ))) * F (c + s • ξ) := by
    rw [h1]
    field_simp
  rw [h3,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  field_simp

/-- A shift of the mark. -/
theorem dust_shift : ∃ K : ℝ, 0 < K ∧ ∀ (c d : Space) (s M : ℝ) (F : Space → ℝ), 0 < s →
    Measurable F → (∀ y, |F y| ≤ M) →
      |∫ y, F (y + d) ∂dust c s - ∫ y, F y ∂dust c s| ≤ K * M * (‖d‖ / s) := by
  obtain ⟨K,hK,h1⟩ := grain_shift
  refine ⟨K,hK,fun c d s M F hs hF hM => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hi {g : Space → ℝ} (hg : Integrable g) :
      Integrable fun ξ => g ξ * F (c + s • ξ) :=
    hg.mul_bdd (c := M) (hF.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun ξ => hM _)
  have h2 := integral_sub_right_eq_self (μ := volume)
    (fun ξ => grain ξ * F (c + s • ξ + d)) (s⁻¹ • d)
  have h3 (ξ : Space) : c + s • (ξ - s⁻¹ • d) + d = c + s • ξ := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    abel
  simp only [h3] at h2
  have h4 : Integrable fun ξ => grain (ξ - s⁻¹ • d) := integrable_grain.comp_sub_right _
  rw [dust_integral c hs.ne',dust_integral c hs.ne',← h2,← integral_sub (hi h4) (hi integrable_grain)]
  simp only [← sub_mul]
  refine (abs_integral_le_integral_abs.trans (integral_mono (hi (h4.sub integrable_grain)).abs
    ((h4.sub integrable_grain).abs.mul_const M) fun ξ => ?_)).trans ?_
  · simp only [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  · rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right (h1 _) hM0).trans_eq ?_
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
