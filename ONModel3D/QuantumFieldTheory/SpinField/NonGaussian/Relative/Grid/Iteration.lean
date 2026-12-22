module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Prices

/-! Iterate the grid estimate for each endpoint. The sum of incoming
weights replaces the number of children in the induction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open Encounter NearLeg MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : Finset Site} {t o : Site}
  {h : Site → ℝ} {ρ K Z C : ℝ} {m n j i : ℕ}

structure Ratio (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (m n j : ℕ) (K C : ℝ) : Prop where
  pos : 1 ≤ C
  small : ∀ i ≤ n+j, (((2:ℝ)^i)^3)^(m-1) ≤ C * scale ν ρ m i
  large : ∀ i, penalty m * (C * scale ν ρ m i) +
    4^m * m * K * scale ν ρ m (n+i) ≤ C * scale ν ρ m (n+i)

theorem exists_ratio (hν : IsFreeBoundaryState betaChi ν)
    (hn : 2 * penalty m ≤ ((2:ℝ)^n)^(gain ρ m)) (j : ℕ) (K : ℝ) :
    ∃ C, Ratio ν ρ m n j K C := by
  let f (i : ℕ) := (((2:ℝ)^i)^3)^(m-1) / scale ν ρ m i
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image (Finset.range (n+j+1)) f
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  let C := max 1 (max (f u) (2 * (4^m * m * K)))
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C,hc,fun i hi => ?_,fun i => ?_⟩
  · rw [← div_le_iff₀ (scale_pos hν ρ m i)]
    exact (hu i (Finset.mem_range.mpr (by omega))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have ha := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hn (scale_pos hν ρ m i).le).trans
      (scale_grow hν ρ m i n)) (zero_le_one.trans hc)
  have hb : 2 * (4^m * m * K) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  linarith only [ha,mul_le_mul_of_nonneg_right hb (scale_pos hν ρ m (n+i)).le]

theorem Prices.iterate (g : Prices ν ρ F μ A h t m n j K Z)
    (r : Ratio ν ρ m n j K C) (hm : 0 < m) (hn : 1 ≤ n) (hZ : 0 ≤ Z)
    (hA : block o i ⊆ A) :
    F.power μ (block o i) m ≤ C * Z * scale ν ρ m i * ∑ x ∈ block o i, h x := by
  induction i using Nat.strong_induction_on generalizing o with
  | ind i ih =>
    have hp := Finset.sum_nonneg (s := block o i) fun x hx => g.nn x (hA hx)
    by_cases hi : i ≤ n+j
    · exact (g.base hm hA).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (r.small i hi) hZ).trans_eq (mul_right_comm _ _ _)) hp)
    obtain ⟨k,hk⟩ : ∃ k, i = n+(k+1) := ⟨i-n-1,by omega⟩
    subst i
    refine (g.step hm (by omega : j ≤ k) hA
      (fun b hb => ih (k+1) (by omega) hb)).trans (mul_le_mul_of_nonneg_right ?_ hp)
    linarith only [mul_le_mul_of_nonneg_right (r.large (k+1)) hZ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
