module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Increment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Weight

/-! An estimate uniform in the reports and their number, at a fixed order and with a bounded
signal. It pays the finitely many exceptional steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record)

variable {A : ℝ}

theorem single_le (hA : 1 ≤ A) (r : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {Q : V → Ω → ℝ} {F : Ω → ℝ} (k : ℕ) (ξ : Record K), Tame μ F → (∀ ω, |F ω| ≤ 1) →
        (∀ x, Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ A) → T.mass k ξ ≠ 0 →
        ∀ x : Fin r → V, |T.single Q F k ξ ⟨r,x⟩| ≤ C := by
  let M : ℝ := Fintype.card (Finset (Fin r)) * A ^ Fintype.card (Fin r)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Fintype.card_pos) (one_le_pow₀ hA)
  obtain ⟨C,hC,h⟩ := exists_removal_bound (J := Fin r) M hM
  refine ⟨C*M,by have := zero_le_one.trans hM; have := zero_le_one.trans hC; positivity,
    fun {Ω V} _ {μ K} T {Q F} k ξ hF hF₁ hQ hQ₁ hm x => ?_⟩
  let f := Q ∘ x
  have hw := T.density_integrable k ξ
  have h₀ := T.density_nonneg k ξ
  have hz := T.mass_nonneg k ξ
  have hf (i : Fin r) := hQ (x i)
  have hf₁ (i : Fin r) := hQ₁ (x i)
  have h₁ := mean_one hm
  have h₂ : ell (moments (T.mean k ξ) (fun _ => 1) f) ≤ M := by
    refine (mean_abs_le hA (Tame.const 1) hf hf₁ hw h₀ hz).trans_eq ?_
    simp only [abs_one]
    exact (congrArg (M * ·) h₁).trans (mul_one M)
  have h₃ : ell (moments (T.mean k ξ) F f) ≤ M := by
    refine (mean_abs_le hA hF hf hf₁ hw h₀ hz).trans ?_
    refine mul_le_of_le_one_right (zero_le_one.trans hM) ?_
    exact (ratio_mono hw h₀ hz hF.abs (Tame.const 1) hF₁).trans_eq h₁
  rw [← T.single_univ k ξ hQ hF]
  exact (abs_le_ell _ _).trans ((ell_mul_le _ _).trans
    (mul_le_mul ((h _ h₂).2 (fun B => #B ≤ 3)) h₃ (ell_nonneg _) (zero_le_one.trans hC)))

theorem single_uniform (hA : 1 ≤ A) (J : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {Q : V → Ω → ℝ} {F : Ω → ℝ} (k : ℕ) (ξ : Record K), Tame μ F → (∀ ω, |F ω| ≤ 1) →
        (∀ x, Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ A) → T.mass k ξ ≠ 0 →
        ∀ a : Entry V, a.1 ≤ J → |T.single Q F k ξ a| ≤ C := by
  choose C hC h using single_le hA
  refine ⟨∑ i ∈ range (J+1), C i,sum_nonneg fun i _ => hC i,
    fun {Ω V} _ {μ K} T {Q F} k ξ hF hF₁ hQ hQ₁ hm a ha => ?_⟩
  exact (h _ T k ξ hF hF₁ hQ hQ₁ hm a.2).trans
    (single_le_sum (fun i _ => hC i) (mem_range.mpr (Nat.lt_succ_of_le ha)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end
