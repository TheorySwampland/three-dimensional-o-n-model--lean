module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Total

/-! An arbitrarily small exponential growth rate for one whole
exploration. All sets reached in at most n visits use the same bounded
measurable majorant. No conditional independence is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal

open Critical NonGaussian MeasureTheory Filter

def slope (δ : ℝ) := (1 + entropy / δ) * (2 * multiplicity)

theorem slope_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ slope δ := by
  have := multiplicity_nonneg
  have := entropy_pos
  unfold slope
  positivity

private theorem budget {δ y v : ℝ} {n : ℕ} (hδ : 0 < δ) (hy : δ * n ≤ y)
    (hv : y ≤ 2 * multiplicity * v) :
    y ≤ -(entropy * n) + slope δ * v := by
  have ha := entropy_pos
  have he := mul_le_mul_of_nonneg_left hy (show 0 ≤ entropy / δ by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hδ.ne'] at he
  have hu := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1 + entropy / δ by positivity)
  unfold slope
  linarith only [he,hu]

/-- For each root and budget the same pointwise upper bound works for
all adaptively chosen, possibly repeated visits. -/
theorem majorant {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (r : Site → Ω → ℝ), (∀ i, Measurable (r i)) →
      (∀ i ω, r i ω ∈ Set.Icc 0 1) →
      (∀ S : Finset Site, (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖) →
        (∫ ω, ∏ i ∈ S, r i ω ∂ν) ≤ ε ^ S.card) →
      ∀ o : Site, ∀ n : ℕ, ∃ W : Ω → ℝ, Measurable W ∧
        (∀ ω, 1 ≤ W ω) ∧ (∃ B : ℝ, ∀ ω, W ω ≤ B) ∧
        (∫ ω, W ω ∂ν) ≤ C * Real.exp (δ * n) ∧
        ∀ S : Finset Site, S.card ≤ n → Rooted o S →
          ∀ ω, Real.exp (2 * ∑ i ∈ S, r i ω) ≤ W ω := by
  let t := slope δ
  have ht : 0 ≤ t := slope_nonneg hδ
  refine ⟨Real.exp (-t),1+Real.exp entropy,Real.exp_pos _,by positivity,?_⟩
  intro Ω _ ν _ r hr hb hs o n
  have hsmall : Small ν r (Real.exp (-t)) := hs
  let a := Real.exp (δ*n)
  let b := Real.exp (-(entropy*n))
  have ha : 1 ≤ a := Real.one_le_exp (by positivity)
  have hbp : 0 ≤ b := (Real.exp_pos _).le
  refine ⟨fun ω => a + b * total r t o n ω,
    measurable_const.add (measurable_const.mul (total_measurable hr t o n)),
    fun ω => le_add_of_le_of_nonneg ha (mul_nonneg hbp (total_nonneg _ _ _ _ _)),
    ⟨a + b * ∑ T ∈ choices o n, Real.exp (t*T.card),
      fun ω => add_le_add le_rfl (mul_le_mul_of_nonneg_left (total_bounded hb ht o n ω) hbp)⟩,
    ?_,?_⟩

  · rw [integral_add (integrable_const _) ((total_integrable hr hb ht o n).const_mul b),
      integral_const, probReal_univ, one_smul, integral_const_mul, add_mul, one_mul]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (hsmall.total_integral hr hb ht o n) hbp).trans ?_)
    have he : b * Real.exp (entropy * (n+1)) = Real.exp entropy := by
      unfold b
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    exact le_mul_of_one_le_right (Real.exp_pos _).le ha
  · intro S hn hS ω
    rcases le_total (2 * ∑ i ∈ S, r i ω) (δ*n) with h | h
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr h)
        (mul_nonneg hbp (total_nonneg _ _ _ _ _))
    obtain ⟨T,hT,ht'⟩ := selection hS hn (fun i => r i ω) (fun i => (hb i ω).1)
    have hu := mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2)
    rw [← mul_assoc] at hu
    apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    refine (Real.exp_le_exp.mpr (budget hδ h hu)).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun U => tilt r t U ω)
        (fun _ _ => (Real.exp_pos _).le) hT) hbp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal
end
