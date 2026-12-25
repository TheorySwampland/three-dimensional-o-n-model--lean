module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Mark
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Size
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum

/-! The factor of a label at the distance `d` from the others is at most the loss with the
exponent `5 / 4`, uniformly for all distances up to a multiple of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Far (loss loss_nonneg)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The ordinary amplitude satisfies the record inequality with the exponent `5 / 2`. -/
theorem axial_record (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ (C : ℝ) (R₀ : ℕ), 0 < C ∧ ∀ R ≥ R₀, IsRecord (axial i j ν) (5/2) C R := by
  have p := Growth.profile h hij
  obtain ⟨R₁,hR₁⟩ := eventually_atTop.mp
    ((hf.newton 1 2 (1/4) one_pos (by norm_num)).and (eventually_ge_atTop 1))
  refine ⟨_,R₁,mul_pos (by positivity) (div_pos (p.pos 0) (p.pos R₁)),
    record_of_step p.pos p.anti (by norm_num) le_rfl fun R hR => ?_⟩
  obtain ⟨h1,h2⟩ := hR₁ R hR
  have hR' : (0:ℝ) < R := by exact_mod_cast h2
  have hn : ‖Tensor.point R (axis (2 * R))‖ = 2 := by
    have h7 : Tensor.point R (axis (2 * R)) = EuclideanSpace.single 0 (2:ℝ) := by
      ext l
      rw [Tensor.point_apply,axis]
      by_cases hl : l = 0
      · subst hl
        simp only [Pi.single_eq_same]
        push_cast
        rw [mul_div_assoc,div_self hR'.ne',mul_one]
        simp
      · simp [hl]
    rw [h7,PiLp.norm_single,Real.norm_of_nonneg (by norm_num)]
  have h3 := (abs_le.mp (h1 (axis (2 * R)) (by rw [hn]; norm_num) (by rw [hn]))).1
  have hg := p.pos R
  have h4 : (1/4 : ℝ) ≤ axial i j ν (2 * R) / axial i j ν R := by
    have h5 : axial i j ν (2 * R) = charge i j 1 ν (axis (2 * R)) := rfl
    rw [h5]
    rw [hn] at h3
    linarith
  rw [le_div_iff₀ hg] at h4
  have h5 : (4:ℝ) ≤ ((2:ℕ):ℝ) ^ (5/2:ℝ) := by
    calc (4:ℝ) = (2:ℝ) ^ (2:ℝ) := by norm_num
      _ ≤ _ := by
        push_cast
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have h6 := p.pos (2 * R)
  nlinarith

/-- One factor of a label is at most the loss. -/
theorem toll_loss (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) : ∃ (C : ℝ) (R₀ : ℕ), 0 < C ∧ ∀ (L R d : ℕ) (b : Bool), 1 ≤ L → R₀ ≤ R →
      1 ≤ d → d ≤ 4 * (L * R) →
        toll i j ν (5/4) b d / unit i j ν R b ≤ C * loss (L * R) d := by
  have p := Growth.profile h hij
  obtain ⟨C₁,R₁,h1⟩ := hr (5/4) (by norm_num)
  obtain ⟨C₂,R₂,hC₂,h2⟩ := axial_record h hij hf
  let A : ℝ := C₂ * (8 ^ (5/2:ℝ) * max 1 (axial i j ν 0 / axial i j ν 1))
  have hA : 0 < A := mul_pos hC₂ (mul_pos (by positivity) (lt_max_of_lt_left one_pos))
  refine ⟨max C₁ 1 + √A,max (max R₁ R₂) 1,by positivity,fun L R d b hL hR hd hdR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  set T := 4 * (L * R) with hT
  have hTR : R ≤ T := by nlinarith
  have hT1 : 1 ≤ T := hR1.trans hTR
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hT' : (0:ℝ) < T := by exact_mod_cast hT1
  have hl : loss (L * R) d = ((T:ℝ) / d) ^ (5/4:ℝ) := by
    rw [loss,hT]
    push_cast
    rfl
  have hl0 := loss_nonneg (L * R) d
  cases b with
  | true =>
    simp only [toll,unit,ite_true]
    have hb := p.double_pos R
    rw [div_le_iff₀ hb]
    have h3 := (Growth.record_iff hT1).mp
      (h1 T (((le_max_left _ _).trans (le_max_left _ _)).trans (hR.trans hTR)))
    calc _ ≤ loss (L * R) d * Growth.envelope i j ν (5/4) T := by
          rw [hl]
          exact Growth.envelope_scale hd hdR
      _ ≤ loss (L * R) d * (max C₁ 1 * double i j ν R) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hl0
          exact mul_le_mul (le_max_left _ _) (Current.double_antitone h hij hTR)
            (p.double_pos T).le (by positivity)
      _ ≤ _ := by nlinarith [Real.sqrt_nonneg A,mul_nonneg hl0 hb.le]
  | false =>
    simp only [toll,unit,Bool.false_eq_true,ite_false]
    have hg := p.pos R
    have h3 := h2 T (((le_max_right _ _).trans (le_max_left _ _)).trans (hR.trans hTR))
    have h4 : axial i j ν (d / 4) ≤ A * ((T:ℝ) / d) ^ (5/2:ℝ) * axial i j ν R := by
      have h5 : axial i j ν T ≤ axial i j ν R := p.anti hTR
      have h6 := p.pos T
      set r := axial i j ν 0 / axial i j ν 1
      have hr1 : 1 ≤ max 1 r := le_max_left _ _
      have h10 (l : ℕ) (hl1 : 1 ≤ l) (hlT : l ≤ T) (hdl : (d:ℝ) ≤ 8 * l) :
          axial i j ν l ≤ C₂ * 8 ^ (5/2:ℝ) * ((T:ℝ) / d) ^ (5/2:ℝ) * axial i j ν R := by
        have hl' : (0:ℝ) < l := by exact_mod_cast hl1
        have h9 : ((T:ℝ) / l) ^ (5/2:ℝ) ≤ 8 ^ (5/2:ℝ) * ((T:ℝ) / d) ^ (5/2:ℝ) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          rw [← mul_div_assoc,div_le_div_iff₀ hl' hd']
          nlinarith
        refine (h3 l hl1 hlT).trans ?_
        rw [mul_assoc C₂ (8 ^ (5/2:ℝ))]
        gcongr
      have hB : 0 ≤ C₂ * 8 ^ (5/2:ℝ) * ((T:ℝ) / d) ^ (5/2:ℝ) * axial i j ν R := by positivity
      have hAB : A * ((T:ℝ) / d) ^ (5/2:ℝ) * axial i j ν R =
          max 1 r * (C₂ * 8 ^ (5/2:ℝ) * ((T:ℝ) / d) ^ (5/2:ℝ) * axial i j ν R) := by
        simp only [A,r]
        ring
      rw [hAB]
      rcases Nat.lt_or_ge d 4 with h7 | h7
      · rw [Nat.div_eq_of_lt h7]
        have h8 := h10 1 le_rfl hT1 (by
          have : (d:ℝ) ≤ 4 := by exact_mod_cast h7.le
          push_cast
          linarith)
        have h11 : axial i j ν 0 = r * axial i j ν 1 := by
          simp only [r]
          rw [div_mul_cancel₀ _ (p.pos 1).ne']
        rw [h11]
        exact mul_le_mul (le_max_right _ _) h8 (p.pos 1).le (by positivity)
      · refine (h10 (d / 4) (by omega) (by omega) ?_).trans (le_mul_of_one_le_left hB hr1)
        exact_mod_cast (by omega : d ≤ 8 * (d / 4))
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hg)]
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_ |>.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hl0) (Real.sqrt_nonneg _))
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hA.le,hl,Real.sqrt_eq_rpow (_ ^ _),
      ← Real.rpow_mul (by positivity)]
    norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
