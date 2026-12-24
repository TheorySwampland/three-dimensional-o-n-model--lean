module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Regular
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Cocycle

/-! The paths of conditional weights of a family of regular energies with uniform
exponential moments of the first variation are uniformly controlled,
continuity/orbit-score.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {T : Turn Ω} {E X Y W F : Ω → ℝ} {C : ℝ}


variable (m ν) in
/-- The common bound of the weighted means at times up to `j`. -/
def envelope (C : ℝ) (X : Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  (4 * C + 1) * Real.exp (C * j * (3 + j)) * cond m ν (fun σ => Real.exp ((3 + j) * |X σ|)) ω

/-- The constant in the fourth moment of the envelope. -/
def envelopeMoment (C : ℝ) (M : ℝ → ℝ) (j : ℕ) : ℝ :=
  ((4 * C + 1) * Real.exp (C * j * (3 + j))) ^ 4 * M (4 * (3 + j))

omit [StandardBorelSpace Ω] in
theorem one_le_integral_exp {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → ℝ}
    (hL : Continuous L) : 1 ≤ (∫ σ, Real.exp (-L σ) ∂μ) * ∫ σ, Real.exp (L σ) ∂μ := by
  have hi : Integrable (fun σ => Real.exp (L σ)) μ := Turn.integrable_continuous hL.rexp
  have hj : Integrable (fun σ => Real.exp (-L σ)) μ := Turn.integrable_continuous hL.neg.rexp
  set c := ∫ σ, Real.exp (L σ) ∂μ
  have hc : 0 < c := integral_exp_pos hi
  have h1 : ∫ σ, (2 / c - Real.exp (L σ) / c ^ 2) ∂μ = 1 / c := by
    rw [integral_sub (integrable_const _) (hi.div_const _), integral_const, probReal_univ, one_smul,
      integral_div]
    change 2 / c - c / c ^ 2 = 1 / c
    field_simp
    ring
  have h2 : 1 / c ≤ ∫ σ, Real.exp (-L σ) ∂μ := by
    rw [← h1]
    refine integral_mono ((integrable_const _).sub (hi.div_const _)) hj fun σ => ?_
    have h3 := Real.exp_pos (L σ)
    simp only [Real.exp_neg]
    rw [← sub_nonneg]
    have : (Real.exp (L σ))⁻¹ - (2 / c - Real.exp (L σ) / c ^ 2) =
        (c - Real.exp (L σ)) ^ 2 / (Real.exp (L σ) * c ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity
  rwa [div_le_iff₀ hc] at h2

namespace IsRegular

theorem abs_ctilt_le (h : IsRegular T E X Y W C)
    (hF : ∀ σ, |F σ| ≤ (4 * C + 1) * Real.exp (3 * |X σ|)) {j : ℕ} {t : ℝ} (ht : |t| ≤ j) (ω : Ω) :
    |ctilt m ν T E F t ω| ≤ envelope m ν C X j ω := by
  have : Nonempty Ω := ⟨ω⟩
  exact h.abs_tilt_le (by linarith [h.nonneg]) (by norm_num) hF ht

theorem one_le_envelope (h : IsRegular T E X Y W C) (j : ℕ) (ω : Ω) :
    1 ≤ envelope m ν C X j ω := by
  have : Nonempty Ω := ⟨ω⟩
  have hC := h.nonneg
  have h1 := h.abs_ctilt_le (m := m) (ν := ν) (F := fun _ => 1) (fun σ => (h.growth (Ω := Ω) σ).1)
    (j := j) (t := 0) (by simp) ω
  rwa [ctilt, Turn.tilt_zero, integral_const, probReal_univ, one_smul, abs_one] at h1

theorem lower (h : IsRegular T E X Y W C) {j : ℕ} {t : ℝ} (ht : |t| ≤ j) (ω : Ω) :
    1 ≤ envelope m ν C X j ω * ctilt m ν T E (fun _ => 1) t ω := by
  have : Nonempty Ω := ⟨ω⟩
  have hC := h.nonneg
  have hE := h.first.base
  have hX := h.first.slope
  have hL : Continuous fun σ => E (T.move t σ) - E σ := (hE.comp (T.continuous_right t)).sub hE
  have h1 := one_le_integral_exp (μ := condExpKernel ν m ω) hL
  have h2 : ctilt m ν T E (fun _ => 1) t ω =
      ∫ σ, Real.exp (E (T.move t σ) - E σ) ∂condExpKernel ν m ω := by
    simp only [ctilt, Turn.tilt, one_mul]
  rw [h2]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => Real.exp_nonneg _))
  rw [envelope, cond, ← integral_const_mul]
  refine integral_mono (Turn.integrable_continuous hL.neg.rexp)
    (Turn.integrable_continuous (by fun_prop)) fun σ => ?_
  have h3 : -(E (T.move t σ) - E σ) ≤ (|X σ| + C * j) * j :=
    (neg_le_abs _).trans ((h.abs_energy t σ).trans (by gcongr))
  have h4 : (|X σ| + C * j) * j ≤ C * j * (3 + j) + (3 + j) * |X σ| := by
    have : 0 ≤ C * j := by positivity
    nlinarith [abs_nonneg (X σ)]
  calc Real.exp (-(E (T.move t σ) - E σ)) ≤ 1 * Real.exp (C * j * (3 + j) + (3 + j) * |X σ|) := by
        rw [one_mul]
        exact Real.exp_le_exp.mpr (h3.trans h4)
    _ ≤ (4 * C + 1) * Real.exp (C * j * (3 + j) + (3 + j) * |X σ|) := by gcongr; linarith
    _ = _ := by rw [Real.exp_add, mul_assoc (4 * C + 1)]

/-- Fourth moments of the envelope. -/
theorem envelope_pow (hm : m ≤ mΩ) (h : IsRegular T E X Y W C) {M : ℝ → ℝ}
    (hM : ∀ r, 0 ≤ r → ∫ σ, Real.exp (r * |X σ|) ∂ν ≤ M r) (j : ℕ) :
    Integrable (fun ω => envelope m ν C X j ω ^ 4) ν ∧
      ∫ ω, envelope m ν C X j ω ^ 4 ∂ν ≤ envelopeMoment C M j := by
  have hX := h.first.slope
  have hc : Continuous fun σ => Real.exp ((3 + j) * |X σ|) := by fun_prop
  obtain ⟨c, h0, hb⟩ := exists_bound hc
  have hcm := (measurable_cond (m := m) (ν := ν) hc).mono hm le_rfl
  have h1 (ω : Ω) : cond m ν (fun σ => Real.exp ((3 + j) * |X σ|)) ω ^ 4 ≤
      cond m ν (fun σ => Real.exp (4 * (3 + j) * |X σ|)) ω := by
    refine (integral_pow_le (by decide) (Turn.integrable_continuous hc)
      (Turn.integrable_continuous (hc.pow 4))).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hc4 : Continuous fun σ => Real.exp (4 * (3 + j) * |X σ|) := by fun_prop
  obtain ⟨d, -, hd⟩ := exists_bound hc4
  have hi4 : Integrable (cond m ν fun σ => Real.exp (4 * (3 + j) * |X σ|)) ν :=
    integrable_bounded ((measurable_cond hc4).mono hm le_rfl) (abs_cond_le hd)
  have hi : Integrable (fun ω => cond m ν (fun σ => Real.exp ((3 + j) * |X σ|)) ω ^ 4) ν :=
    hi4.mono' (hcm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact h1 ω)
  simp only [envelope, mul_pow _ (cond m ν _ _), envelopeMoment]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (integral_mono hi hi4 h1).trans ?_
  rw [integral_cond hm hc4]
  exact hM _ (by positivity)

end IsRegular

/-- Uniform control of the weight paths. -/
theorem controlled {ι : Type*} (hm : m ≤ mΩ) {T : ι → Turn Ω} {E X Y W : ι → Ω → ℝ}
    (h : ∀ i, IsRegular (T i) (E i) (X i) (Y i) (W i) C) {M : ℝ → ℝ}
    (hM : ∀ i r, 0 ≤ r → ∫ σ, Real.exp (r * |X i σ|) ∂ν ≤ M r) :
    IsControlled ν (fun i => weightPath m ν (h i).first) (fun i j => envelope m ν C (X i) j)
      (envelopeMoment C M) where
  measurable i := measurable_weightPath hm (h i).first
  start i ω := by
    change ctilt m ν (T i) (E i) (fun _ => 1) 0 ω = 1
    rw [ctilt, Turn.tilt_zero]
    simp
  measurable_bound i j := by
    have hX := (h i).first.slope
    exact ((measurable_cond (by fun_prop)).mono hm le_rfl).const_mul _
  integrable i j := ((h i).envelope_pow hm (hM i) j).1
  fourth i j := ((h i).envelope_pow hm (hM i) j).2
  one_le i j ω := (h i).one_le_envelope j ω
  upper i j ω t ht := (h i).abs_ctilt_le (fun σ => ((h i).growth (Ω := Ω) σ).1) ht ω
  lipschitz i j ω s t hs ht := by
    have h1 := (convex_Icc (-(j:ℝ)) j).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => ctilt m ν (T i) (E i) (fun _ => 1) t ω) (C := envelope m ν C (X i) j ω)
      (fun r _ => ((h i).hasDerivAt_zero r).hasDerivWithinAt)
      (fun r hr => (h i).abs_ctilt_le (fun σ => ((h i).growth (Ω := Ω) σ).2.1) (abs_le.mpr hr) ω)
      (abs_le.mp ht) (abs_le.mp hs)
    exact h1
  lower i j ω t ht := (h i).lower ht ω

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
