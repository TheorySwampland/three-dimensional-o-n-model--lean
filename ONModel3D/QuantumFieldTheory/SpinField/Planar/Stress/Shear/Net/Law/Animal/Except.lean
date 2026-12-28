module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal

/-! A fixed exceptional set of reports may be charged in full. The
remaining exploration uses the same exponential rate and prefactor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal

open Critical NonGaussian MeasureTheory Filter

theorem majorant_except {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (r : Site → Ω → ℝ) (bad : Finset Site), (∀ i, Measurable (r i)) →
      (∀ i ω, r i ω ∈ Set.Icc 0 1) →
      (∀ S : Finset Site, (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖) →
        Disjoint S bad →
        (∫ ω, ∏ i ∈ S, r i ω ∂ν) ≤ ε ^ S.card) →
      ∀ o : Site, ∀ n : ℕ, ∃ W : Ω → ℝ, Measurable W ∧
        (∀ ω, 1 ≤ W ω) ∧ (∃ B : ℝ, ∀ ω, W ω ≤ B) ∧
        (∫ ω, W ω ∂ν) ≤ Real.exp (2 * bad.card) * (C * Real.exp (δ * n)) ∧
        ∀ S : Finset Site, S.card ≤ n → Rooted o S →
          ∀ ω, Real.exp (2 * ∑ i ∈ S, r i ω) ≤ W ω := by
  obtain ⟨ε,C,hε,hC,hm⟩ := majorant hδ
  refine ⟨ε,C,hε,hC,?_⟩
  intro Ω _ ν _ r bad hr hb hs o n
  let t (i : Site) := if i ∈ bad then fun _ : Ω => (0:ℝ) else r i
  have ht (i) : Measurable (t i) := by
    by_cases hi : i ∈ bad <;> simp only [t,hi,ite_true,ite_false]
    · exact measurable_const
    · exact hr i
  have hu (i ω) : t i ω ∈ Set.Icc 0 1 := by
    by_cases hi : i ∈ bad
    · simp [t,hi]
    · simpa only [t,hi,ite_false] using hb i ω
  have hp : Small ν t ε := by
    intro S hS
    by_cases hd : Disjoint S bad
    · have he (ω) : (∏ i ∈ S, t i ω) = ∏ i ∈ S, r i ω :=
        Finset.prod_congr rfl fun i hi => by
          simp only [t,Finset.disjoint_left.mp hd hi,ite_false]
      simp_rw [he]
      exact hs S hS hd
    · obtain ⟨i,hi,hb'⟩ := Finset.not_disjoint_iff.mp hd
      have he (ω) : (∏ j ∈ S, t j ω) = 0 :=
        Finset.prod_eq_zero hi (by simp [t,hb'])
      simp_rw [he,integral_zero]
      positivity
  obtain ⟨W,hw,hw',⟨B,hB⟩,hi,hp'⟩ := hm ν t ht hu hp o n
  let b := Real.exp (2 * bad.card)
  have hh : 1 ≤ b := Real.one_le_exp (by positivity)
  have h₀ := zero_le_one.trans hh
  refine ⟨fun ω => b * W ω,measurable_const.mul hw,
    fun ω => one_le_mul_of_one_le_of_one_le hh (hw' ω),
    ⟨b*B,fun ω => mul_le_mul_of_nonneg_left (hB ω) h₀⟩,?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi h₀
  intro S hn hS ω
  have hsum : (∑ i ∈ S, r i ω) ≤ bad.card + ∑ i ∈ S, t i ω := by
    calc
      _ ≤ ∑ i ∈ S, ((if i ∈ bad then (1:ℝ) else 0) + t i ω) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ bad
        · simpa only [hi,ite_true,t,add_zero] using (hb i ω).2
        · simp only [hi,ite_false,t,zero_add,le_refl]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
        refine add_le_add ?_ le_rfl
        exact Nat.cast_le.mpr (Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2))
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum
    (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [mul_add,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (hp' S hn hS ω) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal
end
