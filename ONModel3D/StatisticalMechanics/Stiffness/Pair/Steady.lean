module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Reading

/-! The conditional mean of an observable given any σ-algebra which the turns
respect is carried along the orbits by the weight of the total energy,
continuity/scalar-variance/physical.md (3). Second moments of the remainder of
its expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open MeasureTheory ProbabilityTheory
open Orbit

variable {Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {T : Turn Ω} {U D D₁ D₂ X Y W : Ω → ℝ} {C K : ℝ} {M : ℝ → ℝ}

omit [CompactSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] [IsProbabilityMeasure ν] in
variable (ν) in
/-- The turns with the weight of the energy `U` leave the law invariant. -/
def IsSteady (T : Turn Ω) (U : Ω → ℝ) : Prop :=
  ∀ (t : ℝ) (F : Ω → ℝ), Measurable F → (∃ c, ∀ σ, |F σ| ≤ c) →
    ∫ σ, F (T.move t σ) * Real.exp (U (T.move t σ) - U σ) ∂ν = ∫ σ, F σ ∂ν

/-- Every conditional mean is carried along the orbits. -/
theorem IsSteady.transport (hm : m ≤ mΩ) (hT : ∀ t, Measurable[m, m] (T.move t))
    (hU : Continuous U) (h : IsSteady ν T U) (hD : Continuous D) (t : ℝ) : ∀ᵐ ω ∂ν,
      ctilt m ν T U D t ω = cond m ν D (T.move t ω) * ctilt m ν T U (fun _ => 1) t ω := by
  have hq := measurable_ctilt (m := m) (ν := ν) (T := T) (F := fun _ => 1) continuous_const hU t
  obtain ⟨b, -, hqb⟩ := exists_bound_ctilt (m := m) (ν := ν) (T := T) (F := fun _ => 1)
    continuous_const hU t
  obtain ⟨d, -, hDb⟩ := exists_bound_ctilt (m := m) (ν := ν) (T := T) hD hU t
  have hc : Measurable[m] (cond m ν D) := measurable_cond hD
  obtain ⟨c, h0, hcb⟩ := exists_bound hD
  have hcT : Measurable[m] fun ω => cond m ν D (T.move t ω) := hc.comp (hT t)
  refine ae_eq_of_pairing hm (measurable_ctilt hD hU t) (hcT.mul hq) ⟨d, hDb⟩
    (bounded_mul ⟨c, fun σ => abs_cond_le hcb _⟩ ⟨b, hqb⟩) fun A hA hAb => ?_
  obtain ⟨a, ha⟩ := hAb
  let B (ω : Ω) := A (T.move (-t) ω)
  have hB : Measurable[m] B := hA.comp (hT (-t))
  have hBb : ∃ c, ∀ σ, |B σ| ≤ c := ⟨a, fun σ => ha _⟩
  have hAB (ω : Ω) : B (T.move t ω) = A ω := congrArg A (T.move_neg t ω)
  have h1 := h t (fun ω => B ω * D ω) ((hB.mono hm le_rfl).mul hD.measurable)
    (bounded_mul hBb ⟨c, hcb⟩)
  have h2 := h t (fun ω => B ω * cond m ν D ω) ((hB.mul hc).mono hm le_rfl)
    (bounded_mul hBb ⟨c, abs_cond_le hcb⟩)
  rw [integral_mul_cond hm hB hBb hD] at h2
  simp only [hAB] at h1 h2
  have h3 := integral_mul_cond (ν := ν) hm hA ⟨a, ha⟩ (continuous_shifted (T := T) hD hU t)
  have h4 := integral_mul_cond (ν := ν) hm (hA.mul hcT)
    (bounded_mul ⟨a, ha⟩ ⟨c, fun σ => abs_cond_le hcb _⟩)
    (continuous_shifted (T := T) (F := fun _ => 1) continuous_const hU t)
  simp only [ctilt_eq, one_mul, Pi.mul_apply, ← mul_assoc] at h3 h4 ⊢
  rw [h3, h1, ← h2, ← h4]

/-- The constant in the second moment of the remainder. -/
def remainderSquare (C K : ℝ) (M : ℝ → ℝ) : ℝ :=
  2 * ((1 + C) * Real.exp (3 * C) + 2) ^ 2 * (16 * (K + K ^ 4) + 2 * M 12) +
    8 * envelopeMoment C M 1

theorem integral_remainder_sq (hm : m ≤ mΩ) (h : IsRegular T U X Y W C)
    (hM : ∀ r, 0 ≤ r → ∫ σ, Real.exp (r * |X σ|) ∂ν ≤ M r) (hD : Continuous D)
    (hs : ∫ σ, D σ ^ 4 ∂ν ≤ K) :
    Integrable (fun ω => remainder m ν C K X D ω ^ 2) ν ∧
      ∫ ω, remainder m ν C K X D ω ^ 2 ∂ν ≤ remainderSquare C K M := by
  have hX := h.first.slope
  have hmaj : Continuous (majorant K X D) := by unfold majorant; fun_prop
  obtain ⟨h4, h5⟩ := h.envelope_pow hm hM 1
  let c := (1 + C) * Real.exp (3 * C) + 2
  have h1 (ω : Ω) : cond m ν (majorant K X D) ω ^ 2 ≤ cond m ν (fun σ => majorant K X D σ ^ 2) ω :=
    IsRegular.integral_pow_le even_two (Turn.integrable_continuous hmaj)
      (Turn.integrable_continuous (hmaj.pow 2))
  have h2 (ω : Ω) : remainder m ν C K X D ω ^ 2 ≤
      2 * c ^ 2 * cond m ν (fun σ => majorant K X D σ ^ 2) ω + 8 * envelope m ν C X 1 ω ^ 4 := by
    have e : remainder m ν C K X D ω = c * cond m ν (majorant K X D) ω +
      2 * envelope m ν C X 1 ω ^ 2 := rfl
    rw [e]
    nlinarith [sq_nonneg (c * cond m ν (majorant K X D) ω - 2 * envelope m ν C X 1 ω ^ 2),
      mul_le_mul_of_nonneg_left (h1 ω) (sq_nonneg c)]
  have h3 := integrable_cond (m := m) (ν := ν) hm (hmaj.pow 2)
  have hme : Measurable (remainder m ν C K X D) := by
    have hem : Measurable (envelope m ν C X 1) :=
      ((measurable_cond (m := m) (ν := ν) (by fun_prop)).mono hm le_rfl).const_mul _
    exact (((measurable_cond hmaj).mono hm le_rfl).const_mul _).add ((hem.pow_const 2).const_mul _)
  have hi := (h3.const_mul (2 * c ^ 2)).add (h4.const_mul 8)
  have hj : Integrable (fun ω => remainder m ν C K X D ω ^ 2) ν :=
    hi.mono' (hme.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h2 ω)
  refine ⟨hj, (integral_mono hj hi h2).trans ?_⟩
  rw [integral_add' (h3.const_mul _) (h4.const_mul _), integral_const_mul, integral_const_mul,
    integral_cond hm (hmaj.pow 2), remainderSquare]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left h5 (by norm_num))
  have i1 : Integrable (fun σ => D σ ^ 4) ν := Turn.integrable_continuous (by fun_prop)
  have i2 : Integrable (fun σ => Real.exp (12 * |X σ|)) ν := Turn.integrable_continuous (by fun_prop)
  have h6 : ∫ σ, majorant K X D σ ^ 2 ∂ν ≤
      ∫ σ, (16 * (D σ ^ 4 + K ^ 4) + 2 * Real.exp (12 * |X σ|)) ∂ν := by
    refine integral_mono (Turn.integrable_continuous (hmaj.pow 2))
      (((i1.add (integrable_const _)).const_mul 16).add (i2.const_mul 2)) fun σ => ?_
    have e1 : Real.exp (12 * |X σ|) = Real.exp (6 * |X σ|) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    simp only [majorant]
    rw [e1]
    have e2 : ((|D σ| + K) ^ 2) ^ 2 ≤ 8 * (D σ ^ 4 + K ^ 4) := by
      have e3 : (|D σ| + K) ^ 2 ≤ 2 * (D σ ^ 2 + K ^ 2) := by
        nlinarith [sq_abs (D σ), sq_nonneg (|D σ| - K)]
      refine (pow_le_pow_left₀ (sq_nonneg _) e3 2).trans ?_
      nlinarith [sq_nonneg (D σ ^ 2 - K ^ 2)]
    nlinarith [sq_nonneg ((|D σ| + K) ^ 2 - Real.exp (6 * |X σ|))]
  refine h6.trans ?_
  have i3 : Integrable (fun σ => D σ ^ 4 + K ^ 4) ν := i1.add (integrable_const _)
  rw [integral_add (i3.const_mul 16) (i2.const_mul 2), integral_const_mul,
    integral_const_mul, integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul]
  have h7 := hM 12 (by norm_num)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
