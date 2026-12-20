module

public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Probability

/-! Multiply the comparison estimates one section at a time,
os/vector/patch.md, line 67. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal

open MeasureTheory LeeYang

variable {I : Type*} [Fintype I] {N : ℕ+}

theorem mean_nonneg (H : (I → Spin N) → ℝ) {F : (I → Spin N) → ℝ} (hf : ∀ σ, 0 ≤ F σ) :
    0 ≤ LeeYang.mean H F :=
  div_nonneg (integral_nonneg fun σ => mul_nonneg (hf σ) (Real.exp_pos _).le)
    (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem mean_prod_bounds {K : Type*} {H : (I → Spin N) → ℝ}
    {F : K → (I → Spin N) → ℝ} {c : ℝ}
    (hH : Continuous H) (_hc : 0 ≤ c) (hf : ∀ b σ, 0 ≤ F b σ)
    (h : ∀ b (S : Finset K), b ∉ S → Comparable H c (F b) (fun σ => ∏ d ∈ S, F d σ))
    (S : Finset K) :
    let z := ∏ b ∈ S, LeeYang.mean H (F b)
    Real.exp (-((S.card : ℝ) * c)) * z ≤ LeeYang.mean H (fun σ => ∏ b ∈ S, F b σ) ∧
      LeeYang.mean H (fun σ => ∏ b ∈ S, F b σ) ≤ Real.exp ((S.card : ℝ) * c) * z := by
  classical
  dsimp only
  induction S using Finset.induction_on with
  | empty =>
    have h1 : LeeYang.mean H (fun _ => 1) = 1 := by
      simp only [LeeYang.mean, one_mul]
      exact div_self (LeeYang.partition_pos hH).ne'
    simp [h1]
  | @insert b S hb ih =>
    obtain ⟨hl, hu⟩ := (h b S hb).mean hH
    have hm := mean_nonneg H (hf b)
    simp only [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, neg_add, Real.exp_add]
    constructor
    · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ih.1 hm) (Real.exp_pos (-c)).le).trans hl)
      ac_rfl
    · refine hu.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ih.2 hm) (Real.exp_pos c).le).trans_eq ?_)
      ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal
