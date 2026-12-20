module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Weight

/-! A bound uniform in the word, the positive mesh and the spatial cutoff.
The pointwise estimate uses only single-coordinate exponential moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

def growthConstant : ℝ := 2 * Real.exp (envelopeConstant^2)

theorem growthConstant_pos : 0 < growthConstant := by unfold growthConstant; positivity

private theorem product_le_factorial_exp [Nonempty (Fin n)] (v : Fin n → ℝ) :
    ∏ j, v j ≤ (n.factorial : ℝ) * ∑ j, Real.exp |v j| := by
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
    Finset.univ_nonempty
  calc
    _ ≤ |∏ j, v j| := le_abs_self _
    _ = ∏ j, |v j| := Finset.abs_prod _ _
    _ ≤ ∏ _j : Fin n, |v k| :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax
    _ = |v k|^n := Fin.prod_const _ _
    _ ≤ (n.factorial : ℝ) * Real.exp |v k| := by
      rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))]
      exact Real.pow_div_factorial_le_exp _ (abs_nonneg _) _
    _ ≤ (n.factorial : ℝ) * ∑ j, Real.exp |v j| :=
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => (Real.exp_pos |v j|).le) hk) (by positivity)

/-- The product bound also covers the vacuum word, whose expectation
is exactly one. -/
theorem HasComponentPressure.integral_decay_product_le (hp : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (a : Spacing) (S : Finset Site) (l : Fin n → Fin N) :
    (∫ σ, ∏ j, weightedSpin S (decayCoeff ν a) σ (l j) ∂ν.toMeasure) ≤
      growthConstant * (n.factorial : ℝ)^2 := by
  by_cases hn : n = 0
  · subst n
    have he := Real.one_le_exp (sq_nonneg envelopeConstant)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, probReal_univ, one_smul,
      Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, growthConstant]
    linarith
  have : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
  let X (j : Fin n) (σ : SpinConfiguration N) := weightedSpin S (decayCoeff ν a) σ (l j)
  have hc (j : Fin n) : Continuous (X j) := continuous_weightedSpin_apply _ _ _ _
  have hp' : Continuous fun σ => ∏ j, X j σ := continuous_finsetProd _ fun j _ => hc j
  have hi (j) : Integrable (fun σ => Real.exp |X j σ|) ν.toMeasure :=
    (hc j).abs.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu := (integrable_finsetSum Finset.univ (fun j _ => hi j)).const_mul (n.factorial : ℝ)
  refine (integral_mono (hp'.integrable_of_hasCompactSupport (.of_compactSpace _))
    hu (fun σ => product_le_factorial_exp fun j => X j σ)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ ≤ (n.factorial : ℝ) * ∑ _ : Fin n, growthConstant :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => hp.exp_abs_decay_le ht hg a S (l j)) (by positivity)
    _ = (n.factorial : ℝ) * ((n : ℝ) * growthConstant) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (n.factorial : ℝ) * ((n.factorial : ℝ) * growthConstant) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.self_le_factorial n)
          growthConstant_pos.le) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
