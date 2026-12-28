module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Power

/-! The second Ward detector moves just one magnetic probe. A cutoff
stream function realizes a rigid translation near that probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (axisDerivative_comm compact_axisDerivative
  tsupport_axisDerivative_subset)
open scoped Topology ContDiff

variable {μ : FieldLaw 2} {T : Insertion} {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}

/-- The magnetic reading can be measured before a stress insertion
has been constructed. -/
def magneticReading (μ : FieldLaw 2) (u : Test) : ℝ :=
  -u.speed * mixedMoment μ
    ![componentTest 0 (axisDerivative 0 u.left), componentTest 0 u.right]

theorem reading_sum_magnetic (hi : IsStressInsertion G Δ B T) (hw : Ward μ Δ T)
    (u : Test) : reading T u .diagonal + reading T u .shear = magneticReading μ u := by
  rw [reading_sum_integral hi hw u]
  simp only [magneticReading, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem magnetic_translation (hm : UnitCovariance μ Δ) (u : Test) :
    magneticReading μ u =
      u.speed * ∫ p, fderiv ℝ (power Δ) p shift * pairWindow u.left u.right p := by
  let : Measure.IsAddHaarMeasure (volume : Measure Pair) := pairVolume
  have hs (p : Pair) (hp : p ∈ tsupport (pairWindow u.left u.right)) : p.1 ≠ p.2 := by
    obtain ⟨hx, hy⟩ := pairWindow_support _ _ hp
    exact fun he => Set.disjoint_left.mp u.apart (he ▸ hx) hy
  have hb := transpose_derivative (F := power Δ) shift (pairWindow_smooth u.left u.right)
    (pairWindow_compact u.compact_left u.compact_right) (fun p hp => power_smooth Δ (hs p hp))
  have hk := (hm 0 0 (axisDerivative 0 u.left) u.right).2.2
  simp only [ite_true] at hk
  simp only [magneticReading, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  erw [hk]
  conv_rhs => rw [← neg_mul_neg, ← hb]
  apply congrArg ((-u.speed) * ·)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [pairWindow_shift, mul_assoc]
  rfl

theorem reading_translation (hi : IsStressInsertion G Δ B T) (hw : Ward μ Δ T)
    (hm : UnitCovariance μ Δ) (u : Test) :
    reading T u .diagonal + reading T u .shear =
      u.speed * ∫ p, fderiv ℝ (power Δ) p shift * pairWindow u.left u.right p := by
  rw [reading_sum_magnetic hi hw, magnetic_translation hm]

/-- Along the first axis the support of the translating window lies
strictly to the left of the other support. -/
theorem magnetic_translation_pos
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ) (u : Test)
    (hs : 0 < u.speed) (h₁ : ∀ x, 0 ≤ u.left x) (h₂ : ∀ y, 0 ≤ u.right y)
    {x y : Point 2} (hx : u.left x ≠ 0) (hy : u.right y ≠ 0)
    (ho : ∀ x ∈ tsupport ⇑u.left, ∀ y ∈ tsupport ⇑u.right, x 0 < y 0) :
    0 < magneticReading μ u := by
  let : Measure.IsAddHaarMeasure (volume : Measure Pair) := pairVolume
  rw [magnetic_translation hm u]
  have hs' (p : Pair) (hp : p ∈ tsupport (pairWindow u.left u.right)) :
      p.1 0 < p.2 0 :=
    ho _ (pairWindow_support _ _ hp).1 _ (pairWindow_support _ _ hp).2
  apply mul_pos hs
  refine weighted_integral_pos (x₀ := (x, y)) (pairWindow_smooth _ _).continuous
    (pairWindow_compact u.compact_left u.compact_right) ?_
    (fun p hp => power_shift_pos hΔ (hs' p hp))
    (fun p => mul_nonneg (h₁ _) (h₂ _)) (mul_ne_zero hx hy)
  intro p hp
  exact ((power_smooth Δ (p := p) (fun he => (hs' p hp).ne (congrFun he 0))).continuousAt_fderiv
    (by simp)).clm_apply continuousAt_const

theorem reading_translation_pos (hi : IsStressInsertion G Δ B T) (hw : Ward μ Δ T)
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ) (u : Test)
    (hs : 0 < u.speed) (h₁ : ∀ x, 0 ≤ u.left x) (h₂ : ∀ y, 0 ≤ u.right y)
    {x y : Point 2} (hx : u.left x ≠ 0) (hy : u.right y ≠ 0)
    (ho : ∀ x ∈ tsupport ⇑u.left, ∀ y ∈ tsupport ⇑u.right, x 0 < y 0) :
    0 < reading T u .diagonal + reading T u .shear := by
  rw [reading_sum_magnetic hi hw]
  exact magnetic_translation_pos hm hΔ u hs h₁ h₂ hx hy ho

private theorem velocity_unit {ψ : RealTest} {x : Point 2}
    (h : ⇑ψ =ᶠ[𝓝 x] fun y => y 1) :
    ∀ᶠ y in 𝓝 x, ∀ i, velocity ψ i y = (Pi.single 0 1 : Point 2) i := by
  filter_upwards [h.eventuallyEq_nhds] with y hy i
  have e (j : Fin 3) : axisDerivative j ψ y = (Pi.single j 1 : Point 2) 1 := by
    change fderiv ℝ ψ y (Pi.single j 1) = _
    rw [hy.fderiv_eq, (hasFDerivAt_apply (𝕜 := ℝ) 1 y).fderiv]
    rfl
  fin_cases i <;> simp [velocity, e]

private theorem velocity_exists :
    ∃ ψ : RealTest, HasCompactSupport ⇑ψ ∧
      (∀ x : Point 2, ‖x‖ < 1 → ∀ᶠ y in 𝓝 x, ∀ i,
        velocity ψ i y = (Pi.single 0 1 : Point 2) i) ∧
      (∀ x : Point 2, 2 < ‖x‖ → ∀ᶠ y in 𝓝 x, ∀ i, velocity ψ i y = 0) := by
  let b : ContDiffBump (0 : Point 2) := ⟨1, 2, one_pos, one_lt_two⟩
  let F : Point 2 → ℝ := fun x => x 1 * b x
  have hc : HasCompactSupport F := b.hasCompactSupport.mul_left
  have hd : ContDiff ℝ ∞ F := (contDiff_apply ℝ _ 1).mul b.contDiff
  let ψ : RealTest := hc.toSchwartzMap hd
  refine ⟨ψ, hc, fun x hx => velocity_unit ?_, fun x hx => velocity_off ?_⟩
  · filter_upwards [(continuous_norm.tendsto x).eventually_lt_const hx] with y hy
    change y 1 * b y = y 1
    rw [b.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right]
      using hy.le), mul_one]
  · apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [(continuous_norm.tendsto x).eventually_const_lt hx] with y hy
    change y 1 * b y = 0
    have hn : y ∉ Function.support b := by
      rw [b.support_eq, Metric.mem_ball, dist_zero_right]
      exact hy.not_gt
    rw [Function.notMem_support.mp hn, mul_zero]

/-- A positive two-window translation response using only the unit covariance. -/
theorem magnetic_detector (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ) :
    ∃ u : Test, u.speed = 1 ∧ 0 < magneticReading μ u := by
  let z : Point 2 := Pi.single 0 4
  obtain ⟨f, hf⟩ := exists_probe 0 one_pos
  obtain ⟨g, hg⟩ := exists_probe z one_pos
  obtain ⟨ψ, hψ, hin, hout⟩ := velocity_exists
  have hleft (x : Point 2) (hx : x ∈ tsupport ⇑f) : ‖x‖ < 1 := by
    simpa only [dist_zero_right] using hf.support x hx
  have hright (y : Point 2) (hy : y ∈ tsupport ⇑g) : 3 < y 0 := by
    have hb := (norm_le_pi_norm (y - z) 0).trans_lt
      (show ‖y - z‖ < 1 by simpa only [dist_eq_norm] using hg.support y hy)
    rw [Real.norm_eq_abs, Pi.sub_apply, show z 0 = 4 from Pi.single_eq_same _ _] at hb
    linarith only [(abs_lt.mp hb).1]
  have horder (x) (hx : x ∈ tsupport ⇑f) (y) (hy : y ∈ tsupport ⇑g) : x 0 < y 0 := by
    have hu := (norm_le_pi_norm x 0).trans_lt (hleft _ hx)
    rw [Real.norm_eq_abs] at hu
    linarith only [(abs_lt.mp hu).2, hright _ hy]
  have hapart : Disjoint (tsupport ⇑f) (tsupport ⇑g) :=
    Set.disjoint_left.mpr fun x hx hy => (horder x hx x hy).false
  have hfar (y) (hy : y ∈ tsupport ⇑g) : 2 < ‖y‖ := by
    have hn := norm_le_pi_norm y 0
    rw [Real.norm_eq_abs] at hn
    linarith only [hright _ hy, le_abs_self (y 0), hn]
  let u : Test := ⟨f, g, ψ, 1, hf.compact, hg.compact, hψ, hapart,
    fun x hx => hin x (hleft x hx), fun y hy => hout y (hfar y hy)⟩
  exact ⟨u, rfl, magnetic_translation_pos hm hΔ u one_pos hf.nonneg hg.nonneg
    hf.center hg.center horder⟩

/-- Realization of the second row of the Ward system. -/
theorem translation_detector (hi : IsStressInsertion G Δ B T) (hw : Ward μ Δ T)
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ) :
    ∃ u : Test, u.speed = 1 ∧ 0 < reading T u .diagonal + reading T u .shear := by
  obtain ⟨u, hu, hv⟩ := magnetic_detector hm hΔ
  exact ⟨u, hu, (reading_sum_magnetic hi hw u).symm ▸ hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
