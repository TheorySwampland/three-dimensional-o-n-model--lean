module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.PairBound

/-! The two angular responses in a single square budget. The row and column multiplicities are bounded separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}
open Finset

def both (G : Graph N V E) (p : Bool) (Q : XY.Charge (Table V E) → ℝ) (i : Side E) :=
  Q (shifted G p false i) ^ 2 + Q (shifted G p true i) ^ 2

theorem both_nonneg (G : Graph N V E) (p : Bool) (Q : XY.Charge (Table V E) → ℝ)
    (i : Side E) : 0 ≤ both G p Q i := by unfold both; positivity

variable [Fintype E] [DecidableEq V] [DecidableEq E] {t K : ℝ}

theorem expense_near (hd : Fill.Degree G) (p : Bool) (ht : Small t)
    (K : ℝ) {f g : Side E → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, ∑ j ∈ near G p i,
      (2 * tolerance t * f i + (tolerance t * f j + price t K * g j))) ≤
      36 * tolerance t * (∑ i, f i) + 12 * price t K * ∑ i, g i := by
  have hu := ht.tolerance_pos
  have hv := ht.price_nonneg K
  let F i := tolerance t * f i + price t K * g i
  have hF (i) : 0 ≤ F i := add_nonneg (mul_nonneg hu.le (hf i)) (mul_nonneg hv (hg i))
  have h₁ (i : Side E) : ∑ _ ∈ near G p i, 2 * tolerance t * f i ≤
      12 * (2 * tolerance t * f i) := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_card hd p i)
      (mul_nonneg (by positivity) (hf i))
  change (∑ i, ∑ j ∈ near G p i, (2 * tolerance t * f i + F j)) ≤ _
  simp only [sum_add_distrib]
  refine (add_le_add (sum_le_sum fun i _ => h₁ i) (sum_near hd p hF)).trans_eq ?_
  simp only [F, sum_add_distrib, ← mul_sum]
  ring

omit [DecidableEq V] [DecidableEq E] in
theorem expense_single (ht : Small t) (K : ℝ) {f g : Side E → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, (tolerance t * f i + price t K * g i)) ≤
      36 * tolerance t * (∑ i, f i) + 12 * price t K * ∑ i, g i := by
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [mul_nonneg ht.tolerance_pos.le (Finset.sum_nonneg (s := univ) fun i _ => hf i),
    mul_nonneg (ht.price_nonneg K) (Finset.sum_nonneg (s := univ) fun i _ => hg i)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
