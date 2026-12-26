module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Relative

/-! The logarithm of the relative means retains one width and the power for every slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open Finset Table.Partition


private theorem size_mul {Y : Type} [Fintype Y] (c : ℝ) (u : Y → ℝ) :
    size (fun y => c * u y) = |c| * size u := by
  rw [← size_const_mul (abs_nonneg _) u]
  simp only [size,mul_pow,sq_abs]

theorem log {r : ℕ} {V : Type} [Fintype V] {B : Finset (Fin r)}
    {X : Family (Fin r) V} {u z : ℝ} {e : Fin r} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hB : #B ≤ 3)
    (hx : ∀ C ⊆ B, C.Nonempty → size (X C) ≤ Cap.factor e u C * z^#C) :
    size (Cap.logBlock X B) ≤ 162 * (Cap.factor e u B * z^#B) := by
  let c (π : Finpartition B) := (-1:ℝ) ^ (#π.parts - 1) * ((#π.parts - 1).factorial : ℝ)
  have hc (π) : |c π| ≤ 6 := by
    have h₁ := π.card_parts_le_card.trans hB
    unfold c
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
    exact_mod_cast (Nat.factorial_le (show #π.parts - 1 ≤ 3 by omega))
  have hcard : (Fintype.card (Finpartition B) : ℝ) ≤ 27 := by
    have ht : (#B:ℝ) ≤ 3 := by exact_mod_cast hB
    refine (card_partition_le B).trans (?_ : (#B:ℝ)^#B ≤ 27)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ht _).trans ?_
    exact (pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) hB).trans (by norm_num)
  rw [show Cap.logBlock X B = _ from funext (Cap.logBlock_eq X B)]
  refine (size_sum _ (fun π x => c π * ∏ C : π.parts, X C.val (part π C x))).trans
    (le_trans (sum_le_sum (g := fun _ => 6 * (Cap.factor e u B * z^#B)) ?_) ?_)
  · intro π _
    rw [size_mul]
    refine mul_le_mul (hc π) ?_ (size_nonneg _) (by norm_num)
    rw [size_part π X,← prod_coe_sort π.parts (fun C => size (X C)),← Cap.factor_prod e u z π]
    exact prod_le_prod₀ (fun _ _ => size_nonneg _) fun C _ =>
      hx C.val (π.subset C.property) (π.nonempty_of_mem_parts C.property)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith)
    (mul_nonneg (Cap.factor_nonneg e hu B) (pow_nonneg hz _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
